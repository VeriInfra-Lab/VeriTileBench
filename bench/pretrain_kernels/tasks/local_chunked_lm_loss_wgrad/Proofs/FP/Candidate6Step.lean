import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate6
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate6At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_6") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vmax_5_value") :
    ∃ t, WriteStep (model rest) b (widthCandidate6 rows).surfaceBody "candidate_vmax_5_value" rows s t := by
  let next := runCandidate6 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate6 rest rows s b r0 fit capacity⟩,
    frameCandidate6 rest rows s⟩

theorem stepCandidate6 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate6.surfaceBody "candidate_vmax_5_value" 96 s t := by
  rw [←widthCandidate6_exact]
  exact stepCandidate6At rest b 96 s (fit "candidate_vto_copy_6" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vmax_5_value" 96 (by decide))

#axiomsClean stepCandidate6At
#axiomsClean stepCandidate6
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
