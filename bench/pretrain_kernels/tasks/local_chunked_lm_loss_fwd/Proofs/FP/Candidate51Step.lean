import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate51
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate51At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vto_copy_4") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vmax_4_index") :
    ∃ t, WriteStep (model rest) b (widthCandidate51 rows).surfaceBody "candidate_vmax_4_index" rows s t := by
  let next := runCandidate51 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate51 rest rows s b r0 fit capacity⟩,
    frameCandidate51 rest rows s⟩

theorem stepCandidate51 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate51.surfaceBody "candidate_vmax_4_index" 32 s t := by
  rw [←widthCandidate51_exact]
  exact stepCandidate51At rest b 32 s (fit "candidate_vto_copy_4" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vmax_4_index" 32 (by decide))

#axiomsClean stepCandidate51At
#axiomsClean stepCandidate51
end
end VeriTile.Triton.FP.ChunkedLM
