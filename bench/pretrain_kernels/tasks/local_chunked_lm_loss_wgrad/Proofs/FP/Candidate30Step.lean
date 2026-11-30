import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate30
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate30At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vneg_7") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vneg_8") :
    ∃ t, WriteStep (model rest) b (widthCandidate30 rows).surfaceBody "candidate_vneg_8" rows s t := by
  let next := runCandidate30 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate30 rest rows s b r0 fit capacity⟩,
    frameCandidate30 rest rows s⟩

theorem stepCandidate30 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate30.surfaceBody "candidate_vneg_8" 98304 s t := by
  rw [←widthCandidate30_exact]
  exact stepCandidate30At rest b 98304 s (fit "candidate_vneg_7" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_8" 98304 (by decide))

#axiomsClean stepCandidate30At
#axiomsClean stepCandidate30
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
