import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate21
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate21At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vmul_8") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vneg_5") :
    ∃ t, WriteStep (model rest) b (widthCandidate21 rows).surfaceBody "candidate_vneg_5" rows s t := by
  let next := runCandidate21 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate21 rest rows s b r0 fit capacity⟩,
    frameCandidate21 rest rows s⟩

theorem stepCandidate21 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate21.surfaceBody "candidate_vneg_5" 96 s t := by
  rw [←widthCandidate21_exact]
  exact stepCandidate21At rest b 96 s (fit "candidate_vmul_8" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_5" 96 (by decide))

#axiomsClean stepCandidate21At
#axiomsClean stepCandidate21
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
