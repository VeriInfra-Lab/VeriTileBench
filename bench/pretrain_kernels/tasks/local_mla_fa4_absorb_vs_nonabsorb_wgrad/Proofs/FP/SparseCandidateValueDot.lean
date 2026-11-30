import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.Value
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseValueAdjoint.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientNormalizeWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateValueDot

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_absorb_dx
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp canonical_fp32_load indexed_loop read_fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open CandidateScores (backend)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (fp32)
open local_mla_fa4_absorb_dx.CandidateInputAdjoint.Value

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 3600000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def valueWord (i : Nat) := if i = 0 ∨ i = 128 then one32 else zero32

private theorem widened_upstream (i : Nat) (fit : i < 131072) :
    SparseCandidateCasts.wideUpstream .first i = if i = 128 then one32 else zero32 := by
  unfold SparseCandidateCasts.wideUpstream SparseCandidateCasts.upstreamAddress
  simp only [CandidateGradientFirstCasts.address, SparseGradientProjection.projectedGradient]
  have selected : (i / 128 % 128 * 1024 + i / 16384 % 8 * 128 + i % 128 = 1024) ↔ i = 128 := by
    omega
  by_cases active : i = 128
  · rw [if_pos (selected.mpr active), if_pos active]
    decide +kernel
  · rw [if_neg (fun h => active (selected.mp h)), if_neg active]
    decide +kernel

private def leftAddress (g row lane : Nat) : Nat :=
  let i := g % 8 * 16384 + row * 128 + lane
  i / 16384 % 8 * 16384 + i % 128 * 128 + i / 128 % 128

private def rightAddress (g col lane : Nat) : Nat :=
  let i := g % 8 * 16384 + lane * 128 + col
  i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128

private theorem at_lane (g row col lane : Nat) (hg : g < 8) (hr : row < 128)
    (hc : col < 128) (hl : lane < 128) :
    FP.mul .ieeeValue (CandidateGradientNormalizeWords.probability (leftAddress g row lane))
      (SparseCandidateCasts.wideUpstream .first (rightAddress g col lane)) =
      if lane = 1 then valueWord (g * 16384 + row * 128 + col) else zero32 := by
  have addrL : leftAddress g row lane = g * 16384 + lane * 128 + row := by
    dsimp only [leftAddress]
    omega
  have addrR : rightAddress g col lane = g * 16384 + lane * 128 + col := by
    dsimp only [rightAddress]
    omega
  rw [addrL, addrR, widened_upstream _ (by omega)]
  by_cases active : g = 0 ∧ lane = 1 ∧ col = 0
  · rcases active with ⟨rfl, rfl, rfl⟩
    have rowWord := SparseValueWords.candidate_at_row_one ⟨row, hr⟩
    have mask : (row * 128 = 0 ∨ row * 128 = 128) ↔ row < 2 := by omega
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.one_mul, if_pos rfl, valueWord, mask]
    rw [rowWord]
    split <;> decide +kernel
  · have blank : g * 16384 + lane * 128 + col ≠ 128 := by omega
    rw [if_neg blank]
    have zero_mul : FP.mul .ieeeValue
        (CandidateGradientNormalizeWords.probability (g * 16384 + lane * 128 + row)) zero32 = zero32 := by
      unfold CandidateGradientNormalizeWords.probability
      split <;> decide +kernel
    rw [zero_mul]
    by_cases atOne : lane = 1
    · have masked : ¬ (g * 16384 + row * 128 + col = 0 ∨ g * 16384 + row * 128 + col = 128) :=
        by omega
      rw [if_pos atOne, valueWord, if_neg masked]
    · rw [if_neg atOne]

private structure Inputs (s : State Word) : Prop where
  weights : MemoryAs s "candidate_vexp" 131072 (fun i => fp (CandidateGradientNormalizeWords.probability i))
  upstream : MemoryAs s "candidate_vto_copy_39" 131072 (fun i => fp (SparseCandidateCasts.wideUpstream .first i))

private abbrev Result (s : State Word) (count : Nat) :=
  MemoryAs s "candidate_vbmm_14" count (fun i => fp (valueWord i))

private def address {rows cols : Nat} (group : Nat) (i : TileIndex [rows, cols]) : Nat :=
  group * 16384 + i.1.val * 128 + i.2.1.val

private theorem distinct_addresses (g rows cols : Nat) (fit : cols ≤ 128) :
    Function.Injective (@address rows cols g) := by
  intro i j same
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem left_fit (a b c : Nat) : a % 8 * 16384 + b % 128 * 128 + c % 128 < 131072 := by omega
private theorem right_fit (a b c : Nat) : a % 8 * 16384 + b % 128 * 128 + c % 128 < 131072 := by omega

private abbrev numerical (rest : Algebra Word) :=
  VeriTile.Triton.FP.NonAbsorbWideScore.witnessRest (withKeyWidth (CandidateScores.argument rest))

private theorem group_word (rest : Algebra Word) (rows cols : Nat) (s : State Word) (g : Nat)
    (axes : Axes rows cols s) (live : g < 8) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128)
    (input : Inputs s) (i : TileIndex [rows, cols]) :
    (group_run rest rows cols s g axes).val.mem "candidate_vbmm_14" (address g i) = fp (valueWord (address g i)) := by
  simp only [group_run]
  erw [State.scatter_readback "candidate_vbmm_14" (address g) _ _ i (distinct_addresses g rows cols colsFit)]
  try dsimp only
  try simp only [canonical_fp32_load]
  have rowBound := i.1.isLt.trans_le rowsFit
  have colBound := i.2.1.isLt.trans_le colsFit
  let word := valueWord (address g i)
  have product {lane : Fin 128} :
      FP.mul .ieeeValue ((s.mem "candidate_vexp" (leftAddress g i.1.val lane.val)).read .real).f32
        ((s.mem "candidate_vto_copy_39" (rightAddress g i.2.1.val lane.val)).read .real).f32 =
        if lane.val = 1 then word else zero32 := by
    have leftBound : leftAddress g i.1.val lane.val < 131072 := by
      dsimp only [leftAddress]
      omega
    have rightBound : rightAddress g i.2.1.val lane.val < 131072 := by
      dsimp only [rightAddress]
      omega
    rw [input.weights _ leftBound, input.upstream _ rightBound]
    simp only [read_fp]
    exact at_lane g i.1.val i.2.1.val lane.val live rowBound colBound lane.isLt
  have atOne : FP.add .ieeeValue zero32 word = word := by
    unfold word valueWord
    split <;> decide +kernel
  have afterOne : FP.add .ieeeValue word zero32 = word := by
    unfold word valueWord
    split <;> decide +kernel
  apply congrArg (Cell.mk .real)
  apply SparseDot.fp32_product (numerical rest) (1 : Fin 128) _ _ _ word _ _ atOne afterOne
  · have h := product (lane := (1 : Fin 128))
    simpa only [Fin.val_one, if_pos rfl] using h
  · intro lane other
    have off : lane.val ≠ 1 := fun equal => other (Fin.ext equal)
    have h := product (lane := lane)
    rw [if_neg off] at h
    exact h

private theorem group_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word) (g : Nat)
    (axes : Axes rows cols s) (r : RegionName) (offset : Nat)
    (outside : r ≠ "candidate_vbmm_14" ∨ ∀ i : TileIndex [rows, cols], offset ≠ address g i) :
    (group_run rest rows cols s g axes).val.mem r offset = s.mem r offset := by
  simp only [group_run]
  exact State.scatter_frame "candidate_vbmm_14" (address g) _ _ r offset
    (outside.imp_right fun h i _ => h i) _

private structure Progress (seed : State Word) (g : Nat) (s : State Word) : Prop where
  axes : Axes 128 128 s
  words : Result s (g * 16384)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_14" → s.mem r i = seed.mem r i

attribute [local irreducible] prepare group_run in
theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (input : Inputs s) (source0 : 131072 ≤ b "candidate_vexp")
    (source1 : 131072 ≤ b "candidate_vto_copy_39") (out : 131072 ≤ b "candidate_vbmm_14") :
    ∃ t, Trace (backend rest) b (code 128 128).surfaceBody s t ∧ Result t 131072 := by
  let a := prepare rest 128 128 s
  have first : Trace (backend rest) b (axesCode 128 128) s a.val :=
    ⟨a.property, prepare_safe rest 128 128 s b⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have start : Progress s 0 a.val :=
    ⟨axes_ready rest 128 128 s, fun _ i => (Nat.not_lt_zero _ i).elim,
      fun r i _ => congrFun (congrFun same r) i⟩
  have each (g : Nat) (p : State Word) (live : g < 8) (before : Progress s g p) :
      ∃ t, Trace (backend rest) b (groupCode 128 128)
        (p.setReg "r104_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let work := group_run rest 128 128 p g before.axes
    have ran : Trace (backend rest) b (groupCode 128 128)
        (p.setReg "r104_group" .nat [] (fun _ => g)) work.val :=
      ⟨work.property, group_safe rest 128 128 p g before.axes b
        (Nat.le_refl _) (Nat.le_refl _) live source0 source1 out⟩
    have inputHere : Inputs p :=
      ⟨fun i hi => (before.frame _ _ (by decide : ("candidate_vexp" : RegionName) ≠ "candidate_vbmm_14")).trans (input.weights i hi),
        fun i hi => (before.frame _ _ (by decide : ("candidate_vto_copy_39" : RegionName) ≠ "candidate_vbmm_14")).trans (input.upstream i hi)⟩
    refine ⟨work.val, ran, keep_axes rest 128 128 p g before.axes, ?_, ?_⟩
    · intro i inside
      by_cases previous : i < g * 16384
      · have untouched (j : TileIndex [128, 128]) : i ≠ address g j := by unfold address; omega
        exact (group_frame rest 128 128 p g before.axes _ i (Or.inr untouched)).trans
          (before.words i previous)
      · let localIndex := i - g * 16384
        have fit : localIndex < 16384 := by unfold localIndex; omega
        let j := FP.DenseTile.matrixIndex 128 128 localIndex fit
        have flat : j.1.val * 128 + j.2.1.val = localIndex := by
          simpa only [j, TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using
            FP.DenseTile.matrixIndex_offset 128 128 localIndex fit
        have location : address g j = i := by
          unfold address
          unfold localIndex at flat
          omega
        have readback := group_word rest 128 128 p g before.axes live (Nat.le_refl _) (Nat.le_refl _) inputHere j
        exact (congrArg (work.val.mem "candidate_vbmm_14") location).symm.trans
          (readback.trans (congrArg (fun k => fp (valueWord k)) location))
    · intro r off different
      exact (group_frame rest 128 128 p g before.axes r off (Or.inl different)).trans
        (before.frame r off different)
  obtain ⟨t, tail, done⟩ := indexed_loop (backend rest) b "r104_group" 8 (groupCode 128 128)
    (Progress s) a.val start each
  have ran : Trace (backend rest) b (code 128 128).surfaceBody s t := by
    rw [partition]
    exact first.concat tail
  exact ⟨t, ran, done.words⟩

attribute [local irreducible] relabel in
theorem actual (rest : Algebra Word) (s : State Word)
    (weights : MemoryAs s "candidate_vexp" 131072 (fun i => fp (CandidateGradientNormalizeWords.probability i)))
    (upstream : MemoryAs s "candidate_vto_copy_40" 131072 (fun i => fp (SparseCandidateCasts.wideUpstream .first i))) :
    ∃ t, Trace (backend rest) BufferBounds.bounds
      ((local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels.candidate.surfaceBody.drop 526).take 4) s t ∧
      MemoryAs t "candidate_vbmm_14" 131072 (fun i => fp (valueWord i)) := by
  let names := CandidateSparseValueAdjoint.names
  let seed := relabel names.symm s
  have input : Inputs seed :=
    ⟨source_memory (names := names) (by decide +kernel) weights,
      source_memory (names := names) (by decide +kernel) upstream⟩
  obtain ⟨t, run, data⟩ := execute rest CandidateSparseValueAdjoint.former seed input
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have actual := CandidateSparseValueAdjoint.Block.transport (backend rest) s t
    (local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources.pin run source)
  exact ⟨relabel names t, actual,
    target_memory (names := names) (by decide +kernel) data⟩

#axiomsClean actual
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateValueDot
