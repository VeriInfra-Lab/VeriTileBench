import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Pointwise
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original0Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original0Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original1Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original1Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original2Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original2Words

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

theorem original_prelude (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word)
    (weights : Entire s "parameter0" (bf plus16))
    (oldWeight : Entire s "vmul" (bf plus16))
    (selected : Entire s "parameter2" (f32 one32)) :
    ∃ t, Trace (model rest) b (original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody) s t ∧
      (Entire t "vmul" (bf plus16)) ∧
      (Filled t "vto_copy" 320 (f32 one32)) ∧
      (∀ (r : RegionName) i, r ∉ (["vmul", "vgt", "vto_copy"] : List RegionName) → t.mem r i=s.mem r i) := by
  obtain ⟨s0,t0⟩ := stepOriginal0 rest b fit s
  have ran0 : s0 = (runOriginal0 rest 65536 s).val :=
    resultOfRun t0 (by rw [←widthOriginal0_exact]; exact (runOriginal0 rest 65536 s).property)
  have w0 : Filled s0 "vmul" 65536 (bf plus16) := by
    rw [ran0]
    exact observeOriginal0 rest 65536 s (by decide) weights
  have all0 : Entire s0 "vmul" (bf plus16) := by
    intro j
    by_cases isin : j<65536
    · exact w0 j isin
    · rw [t0.frame "vmul" j (Or.inr (by omega))]
      exact oldWeight j
  have selected_at1 : Entire s0 "parameter2" (f32 one32) := by
    intro j
    rw [t0.frame "parameter2" j (Or.inl (by decide))]
    exact selected j
  obtain ⟨s1,t1⟩ := stepOriginal1 rest b fit s0
  have ran1 : s1 = (runOriginal1 rest 320 s0).val :=
    resultOfRun t1 (by rw [←widthOriginal1_exact]; exact (runOriginal1 rest 320 s0).property)
  have w1 : Filled s1 "vgt" 320 (pred Bool.true) := by
    rw [ran1]
    exact observeOriginal1 rest 320 s0 (by decide) selected_at1
  obtain ⟨s2,t2⟩ := stepOriginal2 rest b fit s1
  have ran2 : s2 = (runOriginal2 rest 320 s1).val :=
    resultOfRun t2 (by rw [←widthOriginal2_exact]; exact (runOriginal2 rest 320 s1).property)
  have w2 : Filled s2 "vto_copy" 320 (f32 one32) := by
    rw [ran2]
    exact observeOriginal2 rest 320 s1 (by decide) w1
  have all0_at3 : Entire s2 "vmul" (bf plus16) := by
    intro j
    rw [t2.frame "vmul" j (Or.inl (by decide)), t1.frame "vmul" j (Or.inl (by decide))]
    exact all0 j
  refine ⟨s2,t0.trace.concat (t1.trace.concat (t2.trace)),all0_at3,w2,?_⟩
  intro r i outside
  have avoid0 : r ≠ "vmul" := by intro same; apply outside; rw [same]; simp
  have avoid1 : r ≠ "vgt" := by intro same; apply outside; rw [same]; simp
  have avoid2 : r ≠ "vto_copy" := by intro same; apply outside; rw [same]; simp
  rw [t2.frame r i (Or.inl avoid2),
    t1.frame r i (Or.inl avoid1),
    t0.frame r i (Or.inl avoid0)]

#axiomsClean original_prelude

end
end VeriTile.Triton.FP.ChunkedLM.WGrad
