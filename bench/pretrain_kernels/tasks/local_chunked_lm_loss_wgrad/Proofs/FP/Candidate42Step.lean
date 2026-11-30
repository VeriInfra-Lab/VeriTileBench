import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate42
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate42At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 20480 ≤ b "input0") (fit : rows ≤ 6144) (capacity : rows ≤ b "candidate_vto_copy_9") :
    ∃ t, WriteStep (model rest) b (widthCandidate42 rows).surfaceBody "candidate_vto_copy_9" rows s t := by
  let next := runCandidate42 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate42 rest rows s b r0 fit capacity⟩,
    frameCandidate42 rest rows s⟩

theorem stepCandidate42 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate42.surfaceBody "candidate_vto_copy_9" 6144 s t := by
  rw [←widthCandidate42_exact]
  exact stepCandidate42At rest b 6144 s (fit "input0" 20480 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_9" 6144 (by decide))

#axiomsClean stepCandidate42At
#axiomsClean stepCandidate42
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
