import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate17
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate17At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vsum_2") (fit : rows ≤ 1) (capacity : 1 ≤ b "candidate_vadd") :
    ∃ t, WriteStep (model rest) b (widthCandidate17 rows).surfaceBody "candidate_vadd" 1 s t := by
  let next := runCandidate17 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate17 rest rows s b r0 fit capacity⟩,
    frameCandidate17 rest rows s⟩

theorem stepCandidate17 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate17.surfaceBody "candidate_vadd" 1 s t := by
  rw [←widthCandidate17_exact]
  exact stepCandidate17At rest b 1 s (fit "candidate_vsum_2" 1 (by decide)) (Nat.le_refl _) (fit "candidate_vadd" 1 (by decide))

#axiomsClean stepCandidate17At
#axiomsClean stepCandidate17
end
end VeriTile.Triton.FP.ChunkedLM
