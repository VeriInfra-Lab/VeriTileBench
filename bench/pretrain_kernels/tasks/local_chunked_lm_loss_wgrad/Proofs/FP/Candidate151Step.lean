import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate151
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate151At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vneg_22") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vsum_21") :
    ∃ t, WriteStep (model rest) b (widthCandidate151 rows).surfaceBody "candidate_vsum_21" rows s t := by
  let next := runCandidate151 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate151 rest rows s b r0 fit capacity⟩,
    frameCandidate151 rest rows s⟩

theorem stepCandidate151 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate151.surfaceBody "candidate_vsum_21" 32 s t := by
  rw [←widthCandidate151_exact]
  exact stepCandidate151At rest b 32 s (fit "candidate_vneg_22" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_21" 32 (by decide))

#axiomsClean stepCandidate151At
#axiomsClean stepCandidate151
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
