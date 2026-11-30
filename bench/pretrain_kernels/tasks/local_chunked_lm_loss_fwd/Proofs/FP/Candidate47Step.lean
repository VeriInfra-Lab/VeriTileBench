import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate47
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate47At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vadd_1") (r1 : 1 ≤ b "candidate_vsum_6") (fit : rows ≤ 1) (capacity : 1 ≤ b "candidate_vadd_2") :
    ∃ t, WriteStep (model rest) b (widthCandidate47 rows).surfaceBody "candidate_vadd_2" 1 s t := by
  let next := runCandidate47 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate47 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate47 rest rows s⟩

theorem stepCandidate47 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate47.surfaceBody "candidate_vadd_2" 1 s t := by
  rw [←widthCandidate47_exact]
  exact stepCandidate47At rest b 1 s (fit "candidate_vadd_1" 1 (by decide)) (fit "candidate_vsum_6" 1 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_2" 1 (by decide))

#axiomsClean stepCandidate47At
#axiomsClean stepCandidate47
end
end VeriTile.Triton.FP.ChunkedLM
