import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate135
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate135At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vto_copy_18") (r1 : 320 ≤ b "parameter1") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vgather_13") :
    ∃ t, WriteStep (model rest) b (widthCandidate135 rows).surfaceBody "candidate_vgather_13" rows s t := by
  let next := runCandidate135 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate135 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate135 rest rows s⟩

theorem stepCandidate135 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate135.surfaceBody "candidate_vgather_13" 32 s t := by
  rw [←widthCandidate135_exact]
  exact stepCandidate135At rest b 32 s (fit "candidate_vto_copy_18" 32768 (by decide)) (fit "parameter1" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vgather_13" 32 (by decide))

#axiomsClean stepCandidate135At
#axiomsClean stepCandidate135
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
