import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate110
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate110At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vneg_17") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsum_18") :
    ∃ t, WriteStep (model rest) b (widthCandidate110 rows).surfaceBody "candidate_vsum_18" rows s t := by
  let next := runCandidate110 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate110 rest rows s b r0 fit capacity⟩,
    frameCandidate110 rest rows s⟩

theorem stepCandidate110 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate110.surfaceBody "candidate_vsum_18" 96 s t := by
  rw [←widthCandidate110_exact]
  exact stepCandidate110At rest b 96 s (fit "candidate_vneg_17" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_18" 96 (by decide))

#axiomsClean stepCandidate110At
#axiomsClean stepCandidate110
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
