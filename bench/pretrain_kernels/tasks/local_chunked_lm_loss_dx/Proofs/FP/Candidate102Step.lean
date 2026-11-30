import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate102
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate102At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vsub_23") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vexp_9") :
    ∃ t, WriteStep (model rest) b (widthCandidate102 rows).surfaceBody "candidate_vexp_9" rows s t := by
  let next := runCandidate102 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate102 rest rows s b r0 fit capacity⟩,
    frameCandidate102 rest rows s⟩

theorem stepCandidate102 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate102.surfaceBody "candidate_vexp_9" 98304 s t := by
  rw [←widthCandidate102_exact]
  exact stepCandidate102At rest b 98304 s (fit "candidate_vsub_23" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vexp_9" 98304 (by decide))

#axiomsClean stepCandidate102At
#axiomsClean stepCandidate102
end
end VeriTile.Triton.FP.ChunkedLM.DX
