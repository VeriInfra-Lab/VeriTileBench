import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.SignedQueryDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.QuerySignedProduct
open local_mla_fa4_absorb_dx

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp canonical_fp32_load indexed_loop)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open CandidateScores (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero)
open local_mla_fa4_absorb_dx.CandidateInputAdjoint.Query

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 3600000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

abbrev Products (s : State Word) :=
  ∀ a b : Nat, a < 131072 → b < 196608 →
    IsZero (FP.mul .ieeeValue ((s.mem "candidate_vmul_25" a).read .real).f32
      ((s.mem "candidate_vto_copy_37" b).read .real).f32)

abbrev Result (s : State Word) (count : Nat) :=
  MemoryAs s "candidate_vbmm_12" count (fun _ => fp zero32)

private def address {rows cols : Nat} (group : Nat) (i : TileIndex [rows, cols]) : Nat :=
  group * 24576 + i.1.val * 192 + i.2.1.val

private theorem distinct_addresses (g rows cols : Nat) (fit : cols ≤ 192) :
    Function.Injective (@address rows cols g) := by
  intro i j same
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem left_fit (a b c : Nat) : a % 8 * 16384 + b % 128 * 128 + c % 128 < 131072 := by omega
private theorem right_fit (a b c : Nat) : a % 8 * 24576 + b % 128 * 192 + c % 192 < 196608 := by omega

private abbrev numerical (rest : Algebra Word) :=
  VeriTile.Triton.FP.NonAbsorbWideScore.witnessRest (withKeyWidth (CandidateScores.argument rest))

private theorem group_word (rest : Algebra Word) (rows cols : Nat) (s : State Word) (g : Nat)
    (axes : Axes rows cols s) (fit : cols ≤ 192) (products : Products s) (i : TileIndex [rows, cols]) :
    (group_run rest rows cols s g axes).val.mem "candidate_vbmm_12" (address g i) = fp zero32 := by
  simp only [group_run]
  erw [State.scatter_readback "candidate_vbmm_12" (address g) _ _ i (distinct_addresses g rows cols fit)]
  try dsimp only
  try simp only [canonical_fp32_load]
  apply congrArg (Cell.mk .real)
  apply local_mla_fa4_te_rope_nonabsorb_dx.SignedQueryDot.dot (numerical rest)
  intro lane
  exact products _ _ (left_fit _ _ _) (right_fit _ _ _)

private theorem group_frame (rest : Algebra Word) (rows cols : Nat) (s : State Word) (g : Nat)
    (axes : Axes rows cols s) (r : RegionName) (offset : Nat)
    (outside : r ≠ "candidate_vbmm_12" ∨ ∀ i : TileIndex [rows, cols], offset ≠ address g i) :
    (group_run rest rows cols s g axes).val.mem r offset = s.mem r offset := by
  simp only [group_run]
  exact State.scatter_frame "candidate_vbmm_12" (address g) _ _ r offset
    (outside.imp_right fun h i _ => h i) _

private structure Progress (seed : State Word) (g : Nat) (s : State Word) : Prop where
  axes : Axes 128 192 s
  words : Result s (g * 24576)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_12" → s.mem r i = seed.mem r i

attribute [local irreducible] prepare group_run in
theorem execute (rest : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (products : Products s) (source0 : 131072 ≤ b "candidate_vmul_25")
    (source1 : 196608 ≤ b "candidate_vto_copy_37") (out : 196608 ≤ b "candidate_vbmm_12") :
    ∃ t, Trace (backend rest) b (code 128 192).surfaceBody s t ∧ Result t 196608 := by
  let a := prepare rest 128 192 s
  have first : Trace (backend rest) b (axesCode 128 192) s a.val :=
    ⟨a.property, prepare_safe rest 128 192 s b⟩
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have start : Progress s 0 a.val :=
    ⟨axes_ready rest 128 192 s, fun _ i => (Nat.not_lt_zero _ i).elim,
      fun r i _ => congrFun (congrFun same r) i⟩
  have each (g : Nat) (p : State Word) (live : g < 8) (before : Progress s g p) :
      ∃ t, Trace (backend rest) b (groupCode 128 192)
        (p.setReg "r98_group" .nat [] (fun _ => g)) t ∧ Progress s (g + 1) t := by
    let work := group_run rest 128 192 p g before.axes
    have ran : Trace (backend rest) b (groupCode 128 192)
        (p.setReg "r98_group" .nat [] (fun _ => g)) work.val :=
      ⟨work.property, group_safe rest 128 192 p g before.axes b
        (Nat.le_refl _) (Nat.le_refl _) live source0 source1 out⟩
    have productHere : Products p := by
      intro i j hi hj
      rw [before.frame _ _ (by decide : ("candidate_vmul_25" : RegionName) ≠ "candidate_vbmm_12"),
        before.frame _ _ (by decide : ("candidate_vto_copy_37" : RegionName) ≠ "candidate_vbmm_12")]
      exact products i j hi hj
    refine ⟨work.val, ran, keep_axes rest 128 192 p g before.axes, ?_, ?_⟩
    · intro i inside
      by_cases previous : i < g * 24576
      · have untouched (j : TileIndex [128, 192]) : i ≠ address g j := by unfold address; omega
        exact (group_frame rest 128 192 p g before.axes _ i (Or.inr untouched)).trans
          (before.words i previous)
      · let localIndex := i - g * 24576
        have fit : localIndex < 24576 := by unfold localIndex; omega
        let j := FP.DenseTile.matrixIndex 128 192 localIndex fit
        have flat : j.1.val * 192 + j.2.1.val = localIndex := by
          simpa only [j, TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using
            FP.DenseTile.matrixIndex_offset 128 192 localIndex fit
        have location : address g j = i := by
          unfold address
          unfold localIndex at flat
          omega
        rw [← location]
        exact group_word rest 128 192 p g before.axes (Nat.le_refl _) productHere j
    · intro r off different
      exact (group_frame rest 128 192 p g before.axes r off (Or.inl different)).trans
        (before.frame r off different)
  obtain ⟨t, tail, done⟩ := indexed_loop (backend rest) b "r98_group" 8 (groupCode 128 192)
    (Progress s) a.val start each
  have ran : Trace (backend rest) b (code 128 192).surfaceBody s t := by
    rw [partition]
    exact first.concat tail
  exact ⟨t, ran, done.words⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.QuerySignedProduct
