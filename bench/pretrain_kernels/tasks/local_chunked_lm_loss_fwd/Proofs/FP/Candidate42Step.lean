import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate42
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate42At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vgather_2") (r1 : 96 ≤ b "candidate_vmax_3_value") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsub_7") :
    ∃ t, WriteStep (model rest) b (widthCandidate42 rows).surfaceBody "candidate_vsub_7" rows s t := by
  let next := runCandidate42 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate42 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate42 rest rows s⟩

theorem stepCandidate42 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate42.surfaceBody "candidate_vsub_7" 96 s t := by
  rw [←widthCandidate42_exact]
  exact stepCandidate42At rest b 96 s (fit "candidate_vgather_2" 96 (by decide)) (fit "candidate_vmax_3_value" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_7" 96 (by decide))

#axiomsClean stepCandidate42At
#axiomsClean stepCandidate42
end
end VeriTile.Triton.FP.ChunkedLM
