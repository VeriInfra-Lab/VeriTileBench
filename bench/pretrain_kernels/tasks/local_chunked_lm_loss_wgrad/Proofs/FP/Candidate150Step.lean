import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate150
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate150At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vmul_24") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vneg_22") :
    ∃ t, WriteStep (model rest) b (widthCandidate150 rows).surfaceBody "candidate_vneg_22" rows s t := by
  let next := runCandidate150 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate150 rest rows s b r0 fit capacity⟩,
    frameCandidate150 rest rows s⟩

theorem stepCandidate150 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate150.surfaceBody "candidate_vneg_22" 32768 s t := by
  rw [←widthCandidate150_exact]
  exact stepCandidate150At rest b 32768 s (fit "candidate_vmul_24" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_22" 32768 (by decide))

#axiomsClean stepCandidate150At
#axiomsClean stepCandidate150
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
