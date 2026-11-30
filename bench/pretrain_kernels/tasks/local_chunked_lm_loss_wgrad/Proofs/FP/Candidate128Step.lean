import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate128
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate128At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vmm_13") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vto_copy_18") :
    ∃ t, WriteStep (model rest) b (widthCandidate128 rows).surfaceBody "candidate_vto_copy_18" rows s t := by
  let next := runCandidate128 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate128 rest rows s b r0 fit capacity⟩,
    frameCandidate128 rest rows s⟩

theorem stepCandidate128 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate128.surfaceBody "candidate_vto_copy_18" 32768 s t := by
  rw [←widthCandidate128_exact]
  exact stepCandidate128At rest b 32768 s (fit "candidate_vmm_13" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_18" 32768 (by decide))

#axiomsClean stepCandidate128At
#axiomsClean stepCandidate128
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
