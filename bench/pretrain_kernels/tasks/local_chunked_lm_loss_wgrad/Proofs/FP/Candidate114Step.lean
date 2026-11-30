import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate114
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate114At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vneg_18") (r1 : 320 ≤ b "parameter1") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vgather_11") :
    ∃ t, WriteStep (model rest) b (widthCandidate114 rows).surfaceBody "candidate_vgather_11" rows s t := by
  let next := runCandidate114 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate114 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate114 rest rows s⟩

theorem stepCandidate114 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate114.surfaceBody "candidate_vgather_11" 96 s t := by
  rw [←widthCandidate114_exact]
  exact stepCandidate114At rest b 96 s (fit "candidate_vneg_18" 98304 (by decide)) (fit "parameter1" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vgather_11" 96 (by decide))

#axiomsClean stepCandidate114At
#axiomsClean stepCandidate114
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
