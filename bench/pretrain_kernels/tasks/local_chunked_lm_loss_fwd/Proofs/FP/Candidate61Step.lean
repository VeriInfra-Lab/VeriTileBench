import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate61
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate61At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vmul_4") (fit : rows ≤ 1) (capacity : 1 ≤ b "candidate_vsum_8") :
    ∃ t, WriteStep (model rest) b (widthCandidate61 rows).surfaceBody "candidate_vsum_8" 1 s t := by
  let next := runCandidate61 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate61 rest rows s b r0 fit capacity⟩,
    frameCandidate61 rest rows s⟩

theorem stepCandidate61 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate61.surfaceBody "candidate_vsum_8" 1 s t := by
  rw [←widthCandidate61_exact]
  exact stepCandidate61At rest b 1 s (fit "candidate_vmul_4" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_8" 1 (by decide))

#axiomsClean stepCandidate61At
#axiomsClean stepCandidate61
end
end VeriTile.Triton.FP.ChunkedLM
