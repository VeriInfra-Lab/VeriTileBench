import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate41
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate41At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_3") (r1 : 320 ≤ b "parameter1") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vgather_2") :
    ∃ t, WriteStep (model rest) b (widthCandidate41 rows).surfaceBody "candidate_vgather_2" rows s t := by
  let next := runCandidate41 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate41 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate41 rest rows s⟩

theorem stepCandidate41 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate41.surfaceBody "candidate_vgather_2" 96 s t := by
  rw [←widthCandidate41_exact]
  exact stepCandidate41At rest b 96 s (fit "candidate_vto_copy_3" 98304 (by decide)) (fit "parameter1" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vgather_2" 96 (by decide))

#axiomsClean stepCandidate41At
#axiomsClean stepCandidate41
end
end VeriTile.Triton.FP.ChunkedLM
