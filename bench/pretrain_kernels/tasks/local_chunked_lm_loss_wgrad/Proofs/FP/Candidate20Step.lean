import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate20
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate20At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vmul_7") (r1 : 320 ≤ b "candidate_vto_copy") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vmul_8") :
    ∃ t, WriteStep (model rest) b (widthCandidate20 rows).surfaceBody "candidate_vmul_8" rows s t := by
  let next := runCandidate20 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate20 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate20 rest rows s⟩

theorem stepCandidate20 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate20.surfaceBody "candidate_vmul_8" 96 s t := by
  rw [←widthCandidate20_exact]
  exact stepCandidate20At rest b 96 s (fit "candidate_vmul_7" 1 (by decide)) (fit "candidate_vto_copy" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_8" 96 (by decide))

#axiomsClean stepCandidate20At
#axiomsClean stepCandidate20
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
