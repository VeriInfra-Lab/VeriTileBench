import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate20
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate20At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_2") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vmax_2_value") :
    ∃ t, WriteStep (model rest) b (widthCandidate20 rows).surfaceBody "candidate_vmax_2_value" rows s t := by
  let next := runCandidate20 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate20 rest rows s b r0 fit capacity⟩,
    frameCandidate20 rest rows s⟩

theorem stepCandidate20 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate20.surfaceBody "candidate_vmax_2_value" 96 s t := by
  rw [←widthCandidate20_exact]
  exact stepCandidate20At rest b 96 s (fit "candidate_vto_copy_2" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vmax_2_value" 96 (by decide))

#axiomsClean stepCandidate20At
#axiomsClean stepCandidate20
end
end VeriTile.Triton.FP.ChunkedLM
