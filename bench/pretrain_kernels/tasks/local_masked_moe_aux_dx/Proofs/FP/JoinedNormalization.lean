import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.RoutingBlock13

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open StageSources

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 16000000

def active21 := firstClamp :: secondClamp :: active18
def writes21 := normalizationWrites ++ writes18

private theorem left_untouched (p : RegionPair) (inPrefix : p ∈ active18)
    (q : RegionPair) (inNorm : q ∈ normalizationWrites) : p.original ≠ q.original := by
  have h : active18.any (fun a => normalizationWrites.any (fun b => decide (a.original = b.original))) = Bool.false := by
    decide +kernel
  intro same
  have yes : active18.any (fun a => normalizationWrites.any (fun b => decide (a.original = b.original))) = Bool.true := by
    refine List.any_eq_true.mpr ⟨p, inPrefix, ?_⟩
    exact List.any_eq_true.mpr ⟨q, inNorm, decide_eq_true same⟩
  exact Bool.noConfusion (h.symm.trans yes)

private theorem right_untouched (p : RegionPair) (inPrefix : p ∈ active18)
    (q : RegionPair) (inNorm : q ∈ normalizationWrites) : p.candidate ≠ q.candidate := by
  have h : active18.any (fun a => normalizationWrites.any (fun b => decide (a.candidate = b.candidate))) = Bool.false := by
    decide +kernel
  intro same
  have yes : active18.any (fun a => normalizationWrites.any (fun b => decide (a.candidate = b.candidate))) = Bool.true := by
    refine List.any_eq_true.mpr ⟨p, inPrefix, ?_⟩
    exact List.any_eq_true.mpr ⟨q, inNorm, decide_eq_true same⟩
  exact Bool.noConfusion (h.symm.trans yes)

theorem runNormalization (rest : Algebra Word) (bounds : RegionName → Nat) (c : NormalizationFits bounds)
    (baseA baseB s t : State Word) (related : ReadsAgree active18 s t)
    (outsideA : FrameOriginal writes18 baseA s) (outsideB : FrameCandidate writes18 baseB t) :
    ∃ a b, Trace (model rest) bounds ((originalStages.drop 18).take 3).flatten s a ∧
      Trace (model rest) bounds (((candidateStages.drop 18).take 3).flatten ++
        ((candidateStages.drop 21).take 3).flatten) t b ∧
      ReadsAgree active21 a b ∧ FrameOriginal writes21 baseA a ∧ FrameCandidate writes21 baseB b := by
  obtain ⟨a, b, ra, rb, c1, c2, fa, fb⟩ :=
    normalization rest bounds c s t (related written17 (by simp [active18]))
  refine ⟨a, b, ra, rb, ?_, ?_, ?_⟩
  · intro p member
    rcases List.mem_cons.mp member with rfl | further
    · exact c1
    rcases List.mem_cons.mp further with rfl | earlier
    · exact c2
    intro i inside
    have left := fa p.original i (fun q hq => Or.inl (left_untouched p earlier q hq))
    have right := fb p.candidate i (fun q hq => Or.inl (right_untouched p earlier q hq))
    exact left.trans ((related p earlier i inside).trans right.symm)
  · intro r i outside
    exact (fa r i (fun q hq => outside q (List.mem_append_left _ hq))).trans
      (outsideA r i (fun q hq => outside q (List.mem_append_right _ hq)))
  · intro r i outside
    exact (fb r i (fun q hq => outside q (List.mem_append_left _ hq))).trans
      (outsideB r i (fun q hq => outside q (List.mem_append_right _ hq)))

#axiomsClean runNormalization

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
