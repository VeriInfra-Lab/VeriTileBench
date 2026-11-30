import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate5
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate5At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_1") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vmax_1_value") :
    ∃ t, WriteStep (model rest) b (widthCandidate5 rows).surfaceBody "candidate_vmax_1_value" rows s t := by
  let next := runCandidate5 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate5 rest rows s b r0 fit capacity⟩,
    frameCandidate5 rest rows s⟩

theorem stepCandidate5 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate5.surfaceBody "candidate_vmax_1_value" 96 s t := by
  rw [←widthCandidate5_exact]
  exact stepCandidate5At rest b 96 s (fit "candidate_vto_copy_1" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vmax_1_value" 96 (by decide))

#axiomsClean stepCandidate5At
#axiomsClean stepCandidate5
end
end VeriTile.Triton.FP.ChunkedLM
