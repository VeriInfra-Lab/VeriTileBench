import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate52
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate52At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vto_copy_4") (r1 : 32 ≤ b "candidate_vmax_4_value") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vsub_9") :
    ∃ t, WriteStep (model rest) b (widthCandidate52 rows).surfaceBody "candidate_vsub_9" rows s t := by
  let next := runCandidate52 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate52 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate52 rest rows s⟩

theorem stepCandidate52 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate52.surfaceBody "candidate_vsub_9" 32768 s t := by
  rw [←widthCandidate52_exact]
  exact stepCandidate52At rest b 32768 s (fit "candidate_vto_copy_4" 32768 (by decide)) (fit "candidate_vmax_4_value" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_9" 32768 (by decide))

#axiomsClean stepCandidate52At
#axiomsClean stepCandidate52
end
end VeriTile.Triton.FP.ChunkedLM
