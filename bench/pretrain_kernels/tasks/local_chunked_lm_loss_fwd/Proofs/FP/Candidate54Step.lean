import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate54
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate54At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vexp_3") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vsum_7") :
    ∃ t, WriteStep (model rest) b (widthCandidate54 rows).surfaceBody "candidate_vsum_7" rows s t := by
  let next := runCandidate54 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate54 rest rows s b r0 fit capacity⟩,
    frameCandidate54 rest rows s⟩

theorem stepCandidate54 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate54.surfaceBody "candidate_vsum_7" 32 s t := by
  rw [←widthCandidate54_exact]
  exact stepCandidate54At rest b 32 s (fit "candidate_vexp_3" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_7" 32 (by decide))

#axiomsClean stepCandidate54At
#axiomsClean stepCandidate54
end
end VeriTile.Triton.FP.ChunkedLM
