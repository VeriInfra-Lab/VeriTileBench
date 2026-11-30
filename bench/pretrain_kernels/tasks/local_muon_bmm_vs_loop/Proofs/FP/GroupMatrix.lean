import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.NormalizeBlocks
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.PolynomialLoop
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.OriginalEpilogueArithmetic

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.GroupAgreement
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18500000

theorem original_poly_output (g : Fin 4) :
    OriginalPolynomialStages.updateOutput g 4 = OriginalEpilogueArithmetic.polynomial g := by
  fin_cases g <;> decide

theorem group_matrix_prefix (rest : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (originalNorm : NormalizeBlocks.OriginalBounds limits g)
    (candidateNorm : NormalizeBlocks.CandidateBounds limits)
    (originalPolynomial : ∀ k, OriginalPolynomialStages.IterationBounds limits g k)
    (candidatePolynomial : ∀ k, CandidatePolynomialStages.IterationBounds limits k)
    (s t : State Carrier)
    (gradient : ∀ i < 32768, s.mem (NormalizeBlocks.input g) i =
      t.mem "candidate_vlerp_1" (g.val * 32768 + i)) :
    ∃ lp rp,
      Trace (OriginalGram.model rest) limits
        (NormalizeBlocks.code g ++ PolynomialLoop.original g) s lp ∧
      Trace (OriginalGram.model rest) limits
        (NormalizeBlocks.candidateCode ++ PolynomialLoop.candidate) t rp ∧
      Frames (NormalizeBlocks.originalWindows g ++ PolynomialLoop.originalWrites g) s lp ∧
      Frames (NormalizeBlocks.candidateWindows ++ PolynomialLoop.candidateWrites) t rp ∧
      ∀ i < 32768, lp.mem (OriginalEpilogueArithmetic.polynomial g) i =
        rp.mem "candidate_vbaddbmm_9" (g.val * 32768 + i) := by
  let primitive := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model rest
  let M := OriginalGram.model rest
  obtain ⟨ln,rn,na,nb,lf,rf,values⟩ := NormalizeBlocks.normalized_slices primitive limits g
    originalNorm candidateNorm s t gradient
  have matched : PolynomialAgreement.Agree 32768 g (OriginalPolynomialStages.input g 0)
      (CandidatePolynomialStages.input 0) ln rn := by
    intro i inside
    exact (values i inside).symm
  obtain ⟨lp,rp,pa,pb,matrices,lfp,rfp⟩ := PolynomialLoop.agrees rest limits g
    originalPolynomial candidatePolynomial ln rn matched
  have leftFrames := lf.append lfp
  have rightFrames := rf.append rfp
  refine ⟨lp,rp,na.concat pa,nb.concat pb,leftFrames,rightFrames,?_⟩
  intro i inside
  rw [← original_poly_output]
  exact (matrices i inside).symm

#axiomsClean group_matrix_prefix

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.GroupAgreement
