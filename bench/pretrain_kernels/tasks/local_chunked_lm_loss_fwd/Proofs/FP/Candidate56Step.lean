import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate56
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate56At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vto_copy_4") (r1 : 320 ≤ b "parameter1") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vgather_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate56 rows).surfaceBody "candidate_vgather_3" rows s t := by
  let next := runCandidate56 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate56 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate56 rest rows s⟩

theorem stepCandidate56 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate56.surfaceBody "candidate_vgather_3" 32 s t := by
  rw [←widthCandidate56_exact]
  exact stepCandidate56At rest b 32 s (fit "candidate_vto_copy_4" 32768 (by decide)) (fit "parameter1" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vgather_3" 32 (by decide))

#axiomsClean stepCandidate56At
#axiomsClean stepCandidate56
end
end VeriTile.Triton.FP.ChunkedLM
