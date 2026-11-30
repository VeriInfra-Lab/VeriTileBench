import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate147
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate147At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vsub_27") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vexp_11") :
    ∃ t, WriteStep (model rest) b (widthCandidate147 rows).surfaceBody "candidate_vexp_11" rows s t := by
  let next := runCandidate147 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate147 rest rows s b r0 fit capacity⟩,
    frameCandidate147 rest rows s⟩

theorem stepCandidate147 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate147.surfaceBody "candidate_vexp_11" 32768 s t := by
  rw [←widthCandidate147_exact]
  exact stepCandidate147At rest b 32768 s (fit "candidate_vsub_27" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vexp_11" 32768 (by decide))

#axiomsClean stepCandidate147At
#axiomsClean stepCandidate147
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
