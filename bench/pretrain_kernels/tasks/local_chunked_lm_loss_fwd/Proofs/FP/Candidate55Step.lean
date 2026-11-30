import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate55
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate55At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vsum_7") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vlog_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate55 rows).surfaceBody "candidate_vlog_3" rows s t := by
  let next := runCandidate55 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate55 rest rows s b r0 fit capacity⟩,
    frameCandidate55 rest rows s⟩

theorem stepCandidate55 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate55.surfaceBody "candidate_vlog_3" 32 s t := by
  rw [←widthCandidate55_exact]
  exact stepCandidate55At rest b 32 s (fit "candidate_vsum_7" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vlog_3" 32 (by decide))

#axiomsClean stepCandidate55At
#axiomsClean stepCandidate55
end
end VeriTile.Triton.FP.ChunkedLM
