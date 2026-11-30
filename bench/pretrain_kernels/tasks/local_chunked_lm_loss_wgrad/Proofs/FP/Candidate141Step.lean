import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate141
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate141At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vsum_20") (r1 : 1 ≤ b "candidate_vto_copy_5") (fit : rows ≤ 1) (capacity : 1 ≤ b "candidate_vmul_21") :
    ∃ t, WriteStep (model rest) b (widthCandidate141 rows).surfaceBody "candidate_vmul_21" 1 s t := by
  let next := runCandidate141 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate141 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate141 rest rows s⟩

theorem stepCandidate141 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate141.surfaceBody "candidate_vmul_21" 1 s t := by
  rw [←widthCandidate141_exact]
  exact stepCandidate141At rest b 1 s (fit "candidate_vsum_20" 1 (by decide)) (fit "candidate_vto_copy_5" 1 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_21" 1 (by decide))

#axiomsClean stepCandidate141At
#axiomsClean stepCandidate141
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
