import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate105
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate105At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vmul_19") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vneg_17") :
    ∃ t, WriteStep (model rest) b (widthCandidate105 rows).surfaceBody "candidate_vneg_17" rows s t := by
  let next := runCandidate105 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate105 rest rows s b r0 fit capacity⟩,
    frameCandidate105 rest rows s⟩

theorem stepCandidate105 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate105.surfaceBody "candidate_vneg_17" 98304 s t := by
  rw [←widthCandidate105_exact]
  exact stepCandidate105At rest b 98304 s (fit "candidate_vmul_19" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_17" 98304 (by decide))

#axiomsClean stepCandidate105At
#axiomsClean stepCandidate105
end
end VeriTile.Triton.FP.ChunkedLM.DX
