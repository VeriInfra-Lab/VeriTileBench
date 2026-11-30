import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate53
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate53At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_10") (r1 : 320 ≤ b "parameter1") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vgather_7") :
    ∃ t, WriteStep (model rest) b (widthCandidate53 rows).surfaceBody "candidate_vgather_7" rows s t := by
  let next := runCandidate53 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate53 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate53 rest rows s⟩

theorem stepCandidate53 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate53.surfaceBody "candidate_vgather_7" 96 s t := by
  rw [←widthCandidate53_exact]
  exact stepCandidate53At rest b 96 s (fit "candidate_vto_copy_10" 98304 (by decide)) (fit "parameter1" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vgather_7" 96 (by decide))

#axiomsClean stepCandidate53At
#axiomsClean stepCandidate53
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
