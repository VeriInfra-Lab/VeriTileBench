import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate58
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate58At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vmul_10") (fit : rows ≤ 1) (capacity : 1 ≤ b "candidate_vsum_14") :
    ∃ t, WriteStep (model rest) b (widthCandidate58 rows).surfaceBody "candidate_vsum_14" 1 s t := by
  let next := runCandidate58 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate58 rest rows s b r0 fit capacity⟩,
    frameCandidate58 rest rows s⟩

theorem stepCandidate58 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate58.surfaceBody "candidate_vsum_14" 1 s t := by
  rw [←widthCandidate58_exact]
  exact stepCandidate58At rest b 1 s (fit "candidate_vmul_10" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_14" 1 (by decide))

#axiomsClean stepCandidate58At
#axiomsClean stepCandidate58
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
