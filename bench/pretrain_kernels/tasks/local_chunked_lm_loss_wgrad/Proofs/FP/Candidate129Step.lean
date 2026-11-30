import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate129
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate129At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vto_copy_18") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vmax_8_value") :
    ∃ t, WriteStep (model rest) b (widthCandidate129 rows).surfaceBody "candidate_vmax_8_value" rows s t := by
  let next := runCandidate129 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate129 rest rows s b r0 fit capacity⟩,
    frameCandidate129 rest rows s⟩

theorem stepCandidate129 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate129.surfaceBody "candidate_vmax_8_value" 32 s t := by
  rw [←widthCandidate129_exact]
  exact stepCandidate129At rest b 32 s (fit "candidate_vto_copy_18" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vmax_8_value" 32 (by decide))

#axiomsClean stepCandidate129At
#axiomsClean stepCandidate129
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
