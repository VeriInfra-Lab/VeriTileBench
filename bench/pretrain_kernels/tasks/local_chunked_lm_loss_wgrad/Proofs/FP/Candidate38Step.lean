import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate38
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate38At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vscatter") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vadd_8") :
    ∃ t, WriteStep (model rest) b (widthCandidate38 rows).surfaceBody "candidate_vadd_8" rows s t := by
  let next := runCandidate38 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate38 rest rows s b r0 fit capacity⟩,
    frameCandidate38 rest rows s⟩

theorem stepCandidate38 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate38.surfaceBody "candidate_vadd_8" 98304 s t := by
  rw [←widthCandidate38_exact]
  exact stepCandidate38At rest b 98304 s (fit "candidate_vscatter" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_8" 98304 (by decide))

#axiomsClean stepCandidate38At
#axiomsClean stepCandidate38
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
