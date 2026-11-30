import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate133
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate133At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vneg_19") (r1 : 320 ≤ b "candidate_vto_copy") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vmul_20") :
    ∃ t, WriteStep (model rest) b (widthCandidate133 rows).surfaceBody "candidate_vmul_20" rows s t := by
  let next := runCandidate133 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate133 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate133 rest rows s⟩

theorem stepCandidate133 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate133.surfaceBody "candidate_vmul_20" 32 s t := by
  rw [←widthCandidate133_exact]
  exact stepCandidate133At rest b 32 s (fit "candidate_vneg_19" 32 (by decide)) (fit "candidate_vto_copy" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_20" 32 (by decide))

#axiomsClean stepCandidate133At
#axiomsClean stepCandidate133
end
end VeriTile.Triton.FP.ChunkedLM.DX
