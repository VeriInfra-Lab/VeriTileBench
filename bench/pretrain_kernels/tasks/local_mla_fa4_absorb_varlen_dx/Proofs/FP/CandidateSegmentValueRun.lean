import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateSegmentValue
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateSegmentValueRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf arithmetic indexed_loop)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open CandidateScoreWiden (Segment width start)
open CandidateSegmentValue
open ScoreNormalization

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 18500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

private def weightOffset (seg : Segment) (g row lane : Nat) : Nat :=
  let block := width seg * width seg
  let flat := g % 8 * block + row * width seg + lane
  flat / block % 8 * block + flat / width seg % width seg * width seg + flat % width seg

private def valueOffset (seg : Segment) (g col lane : Nat) : Nat :=
  let flat := g % 8 * area seg + lane * 128 + col
  flat / 128 % width seg * 1024 + flat / area seg % 8 * 128 + flat % 128 + start seg * 1024

private theorem weight_bound (seg : Segment) (g row lane : Nat) :
    weightOffset seg g row lane < 8 * CandidateWideScore.area seg := by
  cases seg <;> simp only [weightOffset, CandidateWideScore.area, width] <;> omega

private theorem value_bound (seg : Segment) (g col lane : Nat) :
    valueOffset seg g col lane < 131072 := by
  cases seg <;> simp only [valueOffset, area, width, start] <;> omega

abbrev ValuesZero (s : State Word) :=
  MemoryAs s "candidate_vbmm_6" 131072 (fun _ => bf plus16)

abbrev Output (seg : Segment) (s : State Word) :=
  MemoryAs s (result seg) (8 * area seg) (fun _ => bf plus16)

private def weights (seg : Segment) (g : Nat) (s : State Word) :
    Values Word .bf16 [width seg, width seg] :=
  fun i => (s.mem (Narrow.target seg) (weightOffset seg g i.1.val i.2.1.val)).read .bf16

private def projected (seg : Segment) (g : Nat) (s : State Word) :
    Values Word .bf16 [width seg, 128] :=
  fun i => (s.mem "candidate_vbmm_6" (valueOffset seg g i.2.1.val i.1.val)).read .bf16

private theorem word_at (rest : Algebra Word) (seg : Segment) (g : Nat) (s : State Word)
    (axes : Axes seg (width seg) 128 s) (i : TileIndex [width seg, 128]) :
    (group_run rest seg (width seg) 128 s g axes).val.mem (result seg) (address seg g i) =
      Cell.mk .bf16 ((backend rest).cast none .fp32 .bf16
        (values (scalar (arithmetic (primitive rest))) .bf16 .bf16 [] (weights seg g s) (projected seg g s) i)) := by
  cases seg
  all_goals
    simp only [group_run]
    erw [State.scatter_readback _ _ _ _ i (address_injective _ _ _ g (Nat.le_refl _))]
    rfl

private theorem zero_at (rest : Algebra Word) (seg : Segment) (g : Nat) (s : State Word)
    (axes : Axes seg (width seg) 128 s) (w : Narrow.Weights seg s) (v : ValuesZero s)
    (i : TileIndex [width seg, 128]) :
    (group_run rest seg (width seg) 128 s g axes).val.mem (result seg) (address seg g i) =
      bf plus16 := by
  rw [word_at]
  apply local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.bf16 (primitive rest) (by cases seg <;> decide)
  intro lane
  let wi := weightOffset seg g i.1.val lane.val
  let vi := valueOffset seg g i.2.1.val lane.val
  change FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue ((s.mem (Narrow.target seg) wi).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vbmm_6" vi).read .bf16).bf) = zero32
  rw [w wi (weight_bound seg g i.1.val lane.val), v vi (value_bound seg g i.2.1.val lane.val),
    read_bf, read_bf]
  change FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (Narrow.narrowedWord seg wi))
    (FP.cast .fp32 .ieeeValue plus16) = zero32
  rw [show FP.cast .fp32 .ieeeValue plus16 = zero32 by decide +kernel]
  exact SegmentRowWords.narrow_times_zero (by cases seg <;> decide) (Softmax.row seg wi) (Softmax.lane seg wi)

private structure Progress (seg : Segment) (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes seg (width seg) 128 t
  words : ∀ i, i < g * area seg → t.mem (result seg) i = bf plus16
  frame : ∀ r i, r ≠ result seg → t.mem r i = s.mem r i

attribute [local irreducible] prepare group_run in
private theorem advance (rest : Algebra Word) (seg : Segment) (g : Nat) (s t : State Word)
    (live : g < 8) (input : Progress seg s g t) (w : Narrow.Weights seg s) (v : ValuesZero s) :
    ∃ u, Trace (backend rest) limits (groupCode seg (width seg) 128)
      (t.setReg "r77_group" .nat [] (fun _ => g)) u ∧ Progress seg s (g + 1) u := by
  let a := group_run rest seg (width seg) 128 t g input.axes
  have ran : Trace (backend rest) limits (groupCode seg (width seg) 128)
      (t.setReg "r77_group" .nat [] (fun _ => g)) a.val :=
    ⟨a.property, group_safe rest seg (width seg) 128 t g input.axes limits (Nat.le_refl _) (Nat.le_refl _) live
      (by cases seg <;> decide +kernel) (by decide +kernel) (by cases seg <;> decide +kernel)⟩
  have wt : Narrow.Weights seg t :=
    fun i live => (input.frame _ i (by cases seg <;> decide)).trans (w i live)
  have vt : ValuesZero t :=
    fun i live => (input.frame _ i (by cases seg <;> decide)).trans (v i live)
  refine ⟨a.val, ran, keep_axes rest seg (width seg) 128 t g input.axes, ?_, ?_⟩
  · intro i inside
    by_cases old : i < g * area seg
    · have outside (j : TileIndex [width seg, 128]) : i ≠ address seg g j := by unfold address; omega
      exact (frame rest seg t g input.axes _ i (.inr outside)).trans (input.words i old)
    · have lower : g * area seg ≤ i := Nat.le_of_not_gt old
      have tail : i - g * area seg < area seg := by
        rw [Nat.add_mul, Nat.one_mul] at inside
        omega
      have positive : 0 < 128 := by decide
      let cell : TileIndex [width seg, 128] :=
        (⟨(i - g * area seg) / (128), (Nat.div_lt_iff_lt_mul positive).2 tail⟩,
         ⟨(i - g * area seg) % (128), Nat.mod_lt _ positive⟩, PUnit.unit)
      have loc : address seg g cell = i := by
        change g * area seg + (i - g * area seg) / (128) * (128) +
          (i - g * area seg) % (128) = i
        have decompose := Nat.mod_add_div (i - g * area seg) (128)
        rw [Nat.mul_comm (128) _] at decompose
        omega
      rw [← loc]
      exact zero_at rest seg g t input.axes wt vt cell
  · intro r i outside
    exact (frame rest seg t g input.axes r i (.inl outside)).trans (input.frame r i outside)

attribute [local irreducible] group_run relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (w : Narrow.Weights seg s) (v : ValuesZero s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Output seg t := by
  let map := names seg
  let seed := relabel map.symm s
  let prepared := prepare rest seg (width seg) 128 seed
  have first : Trace (backend rest) limits (axesCode seg (width seg) 128) seed prepared.val :=
    ⟨prepared.property, prepare_safe rest seg (width seg) 128 seed limits⟩
  have fixed : map.symm.regions = Equiv.refl RegionName := rfl
  have memory (r : RegionName) (i : Nat) : seed.mem r i = s.mem r i := by
    have cell := relabel_mem map.symm s r i
    rw [fixed] at cell
    exact cell
  have init : Progress seg seed 0 prepared.val := ⟨axes_ready rest seg (width seg) 128 seed,
    fun i hi => False.elim (Nat.not_lt_zero i (by simpa using hi)),
    by intro r i _; cases seg <;> rfl⟩
  have seedWeights : Narrow.Weights seg seed := fun i live => (memory _ i).trans (w i live)
  have seedValues : ValuesZero seed := fun i live => (memory _ i).trans (v i live)
  obtain ⟨t, loop, out⟩ := indexed_loop (backend rest) limits "r77_group" 8 (groupCode seg (width seg) 128)
    (Progress seg seed) prepared.val init
    (fun g u live p => advance rest seg g seed u live p seedWeights seedValues)
  have ran : Trace (backend rest) limits (code seg (width seg) 128).surfaceBody seed t := by
    rw [partition]
    exact first.concat loop
  have caps : sourceBounds map limits = limits := rfl
  refine ⟨relabel map t, (source seg).transfer_trace (backend rest) limits s t ran.ran (caps.symm ▸ ran.safe), ?_⟩
  intro i live
  exact (relabel_mem map t (result seg) i).trans (out.words i live)

#axiomsClean weight_bound
#axiomsClean value_bound
#axiomsClean word_at
#axiomsClean zero_at
#axiomsClean advance
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateSegmentValueRun
