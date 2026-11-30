import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate153
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate153At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vneg_22") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vneg_23") :
    ∃ t, WriteStep (model rest) b (widthCandidate153 rows).surfaceBody "candidate_vneg_23" rows s t := by
  let next := runCandidate153 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate153 rest rows s b r0 fit capacity⟩,
    frameCandidate153 rest rows s⟩

theorem stepCandidate153 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate153.surfaceBody "candidate_vneg_23" 32768 s t := by
  rw [←widthCandidate153_exact]
  exact stepCandidate153At rest b 32768 s (fit "candidate_vneg_22" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_23" 32768 (by decide))

#axiomsClean stepCandidate153At
#axiomsClean stepCandidate153
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
