import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate165
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate165At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 20480 ≤ b "input0") (fit : rows ≤ 2048) (capacity : rows ≤ b "candidate_vto_copy_21") :
    ∃ t, WriteStep (model rest) b (widthCandidate165 rows).surfaceBody "candidate_vto_copy_21" rows s t := by
  let next := runCandidate165 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate165 rest rows s b r0 fit capacity⟩,
    frameCandidate165 rest rows s⟩

theorem stepCandidate165 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate165.surfaceBody "candidate_vto_copy_21" 2048 s t := by
  rw [←widthCandidate165_exact]
  exact stepCandidate165At rest b 2048 s (fit "input0" 20480 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_21" 2048 (by decide))

#axiomsClean stepCandidate165At
#axiomsClean stepCandidate165
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
