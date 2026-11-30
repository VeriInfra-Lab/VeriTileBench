import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate7
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate7At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_1") (r1 : 96 ≤ b "candidate_vmax_1_value") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vsub") :
    ∃ t, WriteStep (model rest) b (widthCandidate7 rows).surfaceBody "candidate_vsub" rows s t := by
  let next := runCandidate7 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate7 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate7 rest rows s⟩

theorem stepCandidate7 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate7.surfaceBody "candidate_vsub" 98304 s t := by
  rw [←widthCandidate7_exact]
  exact stepCandidate7At rest b 98304 s (fit "candidate_vto_copy_1" 98304 (by decide)) (fit "candidate_vmax_1_value" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub" 98304 (by decide))

#axiomsClean stepCandidate7At
#axiomsClean stepCandidate7
end
end VeriTile.Triton.FP.ChunkedLM
