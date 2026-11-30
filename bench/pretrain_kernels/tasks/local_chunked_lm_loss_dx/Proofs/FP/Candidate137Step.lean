import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate137
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate137At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vmul_22") (r1 : 320 ≤ b "candidate_vto_copy") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vmul_23") :
    ∃ t, WriteStep (model rest) b (widthCandidate137 rows).surfaceBody "candidate_vmul_23" rows s t := by
  let next := runCandidate137 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate137 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate137 rest rows s⟩

theorem stepCandidate137 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate137.surfaceBody "candidate_vmul_23" 32 s t := by
  rw [←widthCandidate137_exact]
  exact stepCandidate137At rest b 32 s (fit "candidate_vmul_22" 1 (by decide)) (fit "candidate_vto_copy" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_23" 32 (by decide))

#axiomsClean stepCandidate137At
#axiomsClean stepCandidate137
end
end VeriTile.Triton.FP.ChunkedLM.DX
