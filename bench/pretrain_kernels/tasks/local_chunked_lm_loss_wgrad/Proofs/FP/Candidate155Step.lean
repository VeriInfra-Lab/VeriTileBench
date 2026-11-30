import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate155
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate155At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vneg_23") (r1 : 320 ≤ b "parameter1") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vgather_14") :
    ∃ t, WriteStep (model rest) b (widthCandidate155 rows).surfaceBody "candidate_vgather_14" rows s t := by
  let next := runCandidate155 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate155 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate155 rest rows s⟩

theorem stepCandidate155 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate155.surfaceBody "candidate_vgather_14" 32 s t := by
  rw [←widthCandidate155_exact]
  exact stepCandidate155At rest b 32 s (fit "candidate_vneg_23" 32768 (by decide)) (fit "parameter1" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vgather_14" 32 (by decide))

#axiomsClean stepCandidate155At
#axiomsClean stepCandidate155
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
