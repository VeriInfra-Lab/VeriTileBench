import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate136
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate136At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vto_copy_5") (fit : rows ≤ 1) (capacity : 1 ≤ b "candidate_vmul_22") :
    ∃ t, WriteStep (model rest) b (widthCandidate136 rows).surfaceBody "candidate_vmul_22" 1 s t := by
  let next := runCandidate136 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate136 rest rows s b r0 fit capacity⟩,
    frameCandidate136 rest rows s⟩

theorem stepCandidate136 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate136.surfaceBody "candidate_vmul_22" 1 s t := by
  rw [←widthCandidate136_exact]
  exact stepCandidate136At rest b 1 s (fit "candidate_vto_copy_5" 1 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_22" 1 (by decide))

#axiomsClean stepCandidate136At
#axiomsClean stepCandidate136
end
end VeriTile.Triton.FP.ChunkedLM.DX
