import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate58
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate58At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vsub_10") (r1 : 32 ≤ b "candidate_vlog_3") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vsub_11") :
    ∃ t, WriteStep (model rest) b (widthCandidate58 rows).surfaceBody "candidate_vsub_11" rows s t := by
  let next := runCandidate58 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate58 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate58 rest rows s⟩

theorem stepCandidate58 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate58.surfaceBody "candidate_vsub_11" 32 s t := by
  rw [←widthCandidate58_exact]
  exact stepCandidate58At rest b 32 s (fit "candidate_vsub_10" 32 (by decide)) (fit "candidate_vlog_3" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_11" 32 (by decide))

#axiomsClean stepCandidate58At
#axiomsClean stepCandidate58
end
end VeriTile.Triton.FP.ChunkedLM
