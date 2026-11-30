import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardValueZero
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardValueJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateHeadOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardHeadProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf indexed_loop)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateHeadOutput (Axes work prepare prepared safePrepare
  safeWork stableAxes)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyWeight)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 21000000

private abbrev donor := local_mla_fa4_te_rope_thd_absorb_fwd.CandidateHeadOutput.code 128 128
private abbrev axesCode := local_mla_fa4_te_rope_thd_absorb_fwd.CandidateHeadOutput.start 128 128
private abbrev groupCode := local_mla_fa4_te_rope_thd_absorb_fwd.CandidateHeadOutput.body 128 128
private abbrev limits := BufferBounds.bounds

abbrev chunk := (Kernels.candidate.surfaceBody.drop 616).take 4

private def regSwaps : List (RegName × RegName) :=
  ["_row", "_col", "_lane", "_left", "_right", "_value", "_group"].flatMap fun tail =>
    [("r107" ++ tail, "r113" ++ tail), ("r113" ++ tail, "r107" ++ tail)]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vcat_7", "candidate_vcat_6"), ("candidate_vcat_6", "candidate_vcat_7"),
    ("candidate_vbmm_6", "candidate_vbmm_4"), ("candidate_vbmm_4", "candidate_vbmm_6")]

private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regSwaps
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regionSwaps
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem source : ProgramCorrespondence names donor.surfaceBody chunk := by
  prove_gradient_correspondence

private abbrev donorLimits := sourceBounds names limits

abbrev Weights (s : State Word) :=
  MemoryAs s "candidate_vto_copy_5" 1048576
    (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWeight else plus16))

private def ValueRows (s : State Word) : Prop :=
  ∀ off, off < 524288 → ∃ (seg : local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden.Segment)
    (row : Fin (local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden.width seg)),
    s.mem "candidate_vcat_7" off = bf (ForwardValueWords.word row)

private def address {rows cols : Nat} (g : Nat) (i : TileIndex [rows, cols]) := g * 16384 + i.1.val * 128 + i.2.1.val

private theorem injective_address (g : Nat) : Function.Injective (@address 128 128 g) := by
  intro i j equal
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  unfold address at equal
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem zero_at (rest : Algebra Word) (s : State Word) (g : Fin 8) (axes : Axes 128 128 s)
    (p : ValueRows s) (v : Weights s) (i : TileIndex [128, 128]) :
    (work (primitive rest) 128 128 s g.val axes).val.mem "candidate_vbmm_6" (address g.val i) = bf plus16 := by
  simp only [work]
  erw [State.scatter_readback "candidate_vbmm_6" (address g.val) _ _ i (injective_address g.val)]
  apply local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.bf16 (primitive rest) (by decide : 0 < 512)
  intro lane
  let x := g.val % 8 * 65536 + i.1.val * 512 + lane.val
  let y := g.val % 8 * 65536 + lane.val * 128 + i.2.1.val
  let pAt := x / 512 % 128 * 4096 + x / 65536 % 8 * 512 + x % 512
  let vAt := y / 65536 % 8 * 131072 + y % 128 * 512 + y / 128 % 512 + 65536
  change FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vcat_7" pAt).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vto_copy_5" vAt).read .bf16).bf) = zero32
  have gh := g.isLt
  have cl := i.2.1.isLt
  have ln := lane.isLt
  have vOffset : vAt = g.val * 131072 + i.2.1.val * 512 + lane.val + 65536 := by
    dsimp [vAt, y]
    omega
  have divided : (g.val * 131072 + i.2.1.val * 512 + lane.val + 65536) / 512 =
      g.val * 256 + i.2.1.val + 128 := by omega
  have off : vAt / 512 % 256 ≠ 0 := by rw [vOffset, divided]; omega
  obtain ⟨seg, row, value⟩ := p pAt (by dsimp [pAt]; omega)
  rw [value, v vAt (by rw [vOffset]; omega)]
  simp only [if_neg (fun h : vAt / 512 % 256 = 0 ∧ vAt % 512 = 0 => off h.1), read_bf]
  exact ForwardValueWords.zero_left seg row

private theorem frame (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) (r : RegionName) (off : Nat)
    (outside : r ≠ "candidate_vbmm_6" ∨ ∀ i : TileIndex [rows, cols], off ≠ address g i) :
    (work rest rows cols s g axes).val.mem r off = s.mem r off := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_6" (address g) _ _ r off
    (outside.imp_right fun h i _ => h i) _

private structure Progress (s : State Word) (g : Nat) (t : State Word) : Prop where
  axes : Axes 128 128 t
  cells : ∀ i, i < g * 16384 → t.mem "candidate_vbmm_6" i = bf plus16
  retained : ∀ (r : RegionName) i, r ≠ "candidate_vbmm_6" → t.mem r i = s.mem r i

attribute [local irreducible] work in
private theorem advance (rest : Algebra Word) (g : Nat) (s t : State Word) (active : g < 8)
    (data : Progress s g t) (p : ValueRows s) (v : Weights s) :
    ∃ u, Trace (backend rest) donorLimits groupCode (t.setReg "r107_group" .nat [] (fun _ => g)) u ∧
      Progress s (g + 1) u := by
  let u := work (primitive rest) 128 128 t g data.axes
  have safe := safeWork (primitive rest) 128 128 t g data.axes donorLimits (by decide) (by decide) active
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have pt : ValueRows t := by
    intro off live
    obtain ⟨seg, row, eq⟩ := p off live
    exact ⟨seg, row, (data.retained _ off (by decide)).trans eq⟩
  have vt : Weights t := by
    intro off live
    exact (data.retained _ off (by decide)).trans (v off live)
  refine ⟨u.val, ⟨u.property, safe⟩, stableAxes (primitive rest) _ _ t g data.axes, ?_, ?_⟩
  · intro i hi
    by_cases old : i < g * 16384
    · have misses (j : TileIndex [128,128]) : i ≠ address g j := by unfold address; omega
      exact (frame (primitive rest) 128 128 t g data.axes _ i (.inr misses)).trans (data.cells i old)
    · let off := i - g * 16384
      let j : TileIndex [128, 128] := (⟨off / 128, by dsimp [off]; omega⟩,
        ⟨off % 128, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
      have h : address g j = i := by dsimp [address, j, off]; omega
      exact h ▸ zero_at rest t ⟨g,active⟩ data.axes pt vt j
  · intro r i outside
    exact (frame (primitive rest) 128 128 t g data.axes r i (.inl outside)).trans (data.retained r i outside)

attribute [local irreducible] work relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (p : ForwardValueJoin.Packed s) (v : Weights s) :
    ∃ t, Trace (backend rest) limits chunk s t ∧ MemoryAs t "candidate_vbmm_4" 131072 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  let a := prepare (primitive rest) 128 128 seed
  have atAxes := prepared (primitive rest) 128 128 seed
  have initial : Progress a.val 0 a.val := ⟨atAxes, fun _ h => False.elim (by omega), fun _ _ _ => rfl⟩
  have same : a.val.mem = seed.mem := rfl
  have values : ValueRows a.val := by
    intro off live
    obtain ⟨seg, row, eq⟩ := p off live
    have before := relabel_mem names.symm s "candidate_vcat_6" off
    have mapped : names.symm.regions "candidate_vcat_6" = "candidate_vcat_7" := by decide +kernel
    rw [mapped] at before
    exact ⟨seg, row, (congrFun (congrFun same _) off).trans (before.trans eq)⟩
  have weights : Weights a.val := by
    intro off live
    have before := relabel_mem names.symm s "candidate_vto_copy_5" off
    have mapped : names.symm.regions "candidate_vto_copy_5" = "candidate_vto_copy_5" := by decide +kernel
    rw [mapped] at before
    exact (congrFun (congrFun same _) off).trans (before.trans (v off live))
  obtain ⟨t, loop, observed⟩ := indexed_loop (backend rest) donorLimits "r107_group" 8 groupCode
    (Progress a.val) a.val initial (fun g u active q => advance rest g a.val u active q values weights)
  have launched : Trace (backend rest) donorLimits axesCode seed a.val :=
    ⟨a.property, safePrepare (primitive rest) 128 128 seed donorLimits⟩
  have checked : Trace (backend rest) donorLimits donor.surfaceBody seed t := by
    rw [local_mla_fa4_te_rope_thd_absorb_fwd.CandidateHeadOutput.split]
    exact launched.concat loop
  refine ⟨relabel names t, source.transfer_trace (backend rest) limits s t checked.ran checked.safe, ?_⟩
  intro off live
  have word := relabel_mem names t "candidate_vbmm_6" off
  have mapped : names.regions "candidate_vbmm_6" = "candidate_vbmm_4" := by decide +kernel
  rw [mapped] at word
  exact word.trans (observed.cells off live)

#axiomsClean source
#axiomsClean zero_at
#axiomsClean advance
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ForwardHeadProjection
