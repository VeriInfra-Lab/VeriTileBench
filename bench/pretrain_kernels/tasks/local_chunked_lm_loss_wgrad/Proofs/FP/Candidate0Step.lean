import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate0
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate0At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 65536 ≤ b "parameter0") (fit : rows ≤ 65536) (capacity : rows ≤ b "candidate_vmul") :
    ∃ t, WriteStep (model rest) b (widthCandidate0 rows).surfaceBody "candidate_vmul" rows s t := by
  let next := runCandidate0 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate0 rest rows s b r0 fit capacity⟩,
    frameCandidate0 rest rows s⟩

theorem stepCandidate0 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate0.surfaceBody "candidate_vmul" 65536 s t := by
  rw [←widthCandidate0_exact]
  exact stepCandidate0At rest b 65536 s (fit "parameter0" 65536 (by decide)) (Nat.le_refl _) (fit "candidate_vmul" 65536 (by decide))

#axiomsClean stepCandidate0At
#axiomsClean stepCandidate0
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
