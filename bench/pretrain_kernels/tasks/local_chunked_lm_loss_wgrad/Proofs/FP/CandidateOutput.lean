import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Pointwise
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate168Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate168Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate169Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate169Words

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.ChunkedLM (model bf f32 pred signed Filled Entire vocabSize)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidate_output (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word)
    (summed : s.mem "candidate_vadd_27" 64 = f32 one32) :
    ∃ t, Trace (model rest) b (candidate168.surfaceBody ++ candidate169.surfaceBody) s t ∧
      (t.mem "out" 64 = bf unit16) ∧
      (∀ (r : RegionName) i, r ∉ (["candidate_vto_copy_22", "out"] : List RegionName) → t.mem r i=s.mem r i) := by
  obtain ⟨s168,t168⟩ := stepCandidate168 rest b fit s
  have ran168 : s168 = (runCandidate168 rest 65536 s).val :=
    resultOfRun t168 (by rw [←widthCandidate168_exact]; exact (runCandidate168 rest 65536 s).property)
  have w168 : s168.mem "candidate_vto_copy_22" 64 = bf unit16 := by
    rw [ran168]
    exact observeCandidate168 rest 65536 s (by decide) (by decide) summed
  obtain ⟨s169,t169⟩ := stepCandidate169 rest b fit s168
  have ran169 : s169 = (runCandidate169 rest 65536 s168).val :=
    resultOfRun t169 (by rw [←widthCandidate169_exact]; exact (runCandidate169 rest 65536 s168).property)
  have w169 : s169.mem "out" 64 = bf unit16 := by
    rw [ran169]
    exact observeCandidate169 rest 65536 s168 (by decide) (by decide) w168
  refine ⟨s169,t168.trace.concat (t169.trace),w169,?_⟩
  intro r i outside
  have avoid168 : r ≠ "candidate_vto_copy_22" := by intro same; apply outside; rw [same]; simp
  have avoid169 : r ≠ "out" := by intro same; apply outside; rw [same]; simp
  rw [t169.frame r i (Or.inl avoid169),
    t168.frame r i (Or.inl avoid168)]

#axiomsClean candidate_output

end
end VeriTile.Triton.FP.ChunkedLM.WGrad
