import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate66
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate66At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vmul_14") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vneg_12") :
    ∃ t, WriteStep (model rest) b (widthCandidate66 rows).surfaceBody "candidate_vneg_12" rows s t := by
  let next := runCandidate66 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate66 rest rows s b r0 fit capacity⟩,
    frameCandidate66 rest rows s⟩

theorem stepCandidate66 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate66.surfaceBody "candidate_vneg_12" 98304 s t := by
  rw [←widthCandidate66_exact]
  exact stepCandidate66At rest b 98304 s (fit "candidate_vmul_14" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_12" 98304 (by decide))

#axiomsClean stepCandidate66At
#axiomsClean stepCandidate66
end
end VeriTile.Triton.FP.ChunkedLM.DX
