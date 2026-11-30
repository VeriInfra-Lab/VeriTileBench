import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate82
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate82At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_11") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vto_copy_12") :
    ∃ t, WriteStep (model rest) b (widthCandidate82 rows).surfaceBody "candidate_vto_copy_12" rows s t := by
  let next := runCandidate82 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate82 rest rows s b r0 fit capacity⟩,
    frameCandidate82 rest rows s⟩

theorem stepCandidate82 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate82.surfaceBody "candidate_vto_copy_12" 98304 s t := by
  rw [←widthCandidate82_exact]
  exact stepCandidate82At rest b 98304 s (fit "candidate_vto_copy_11" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_12" 98304 (by decide))

#axiomsClean stepCandidate82At
#axiomsClean stepCandidate82
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
