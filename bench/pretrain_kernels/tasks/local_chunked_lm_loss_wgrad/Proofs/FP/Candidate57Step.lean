import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate57
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate57At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_9") (r1 : 320 ≤ b "candidate_vto_copy") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vmul_10") :
    ∃ t, WriteStep (model rest) b (widthCandidate57 rows).surfaceBody "candidate_vmul_10" rows s t := by
  let next := runCandidate57 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate57 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate57 rest rows s⟩

theorem stepCandidate57 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate57.surfaceBody "candidate_vmul_10" 96 s t := by
  rw [←widthCandidate57_exact]
  exact stepCandidate57At rest b 96 s (fit "candidate_vneg_9" 96 (by decide)) (fit "candidate_vto_copy" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_10" 96 (by decide))

#axiomsClean stepCandidate57At
#axiomsClean stepCandidate57
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
