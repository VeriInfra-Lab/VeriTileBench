import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate8
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate8At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vsub") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vexp") :
    ∃ t, WriteStep (model rest) b (widthCandidate8 rows).surfaceBody "candidate_vexp" rows s t := by
  let next := runCandidate8 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate8 rest rows s b r0 fit capacity⟩,
    frameCandidate8 rest rows s⟩

theorem stepCandidate8 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate8.surfaceBody "candidate_vexp" 98304 s t := by
  rw [←widthCandidate8_exact]
  exact stepCandidate8At rest b 98304 s (fit "candidate_vsub" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vexp" 98304 (by decide))

#axiomsClean stepCandidate8At
#axiomsClean stepCandidate8
end
end VeriTile.Triton.FP.ChunkedLM
