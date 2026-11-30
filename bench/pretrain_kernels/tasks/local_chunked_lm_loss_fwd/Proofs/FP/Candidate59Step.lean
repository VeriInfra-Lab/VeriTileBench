import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate59
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate59At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vsub_11") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vneg_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate59 rows).surfaceBody "candidate_vneg_3" rows s t := by
  let next := runCandidate59 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate59 rest rows s b r0 fit capacity⟩,
    frameCandidate59 rest rows s⟩

theorem stepCandidate59 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate59.surfaceBody "candidate_vneg_3" 32 s t := by
  rw [←widthCandidate59_exact]
  exact stepCandidate59At rest b 32 s (fit "candidate_vsub_11" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_3" 32 (by decide))

#axiomsClean stepCandidate59At
#axiomsClean stepCandidate59
end
end VeriTile.Triton.FP.ChunkedLM
