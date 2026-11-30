import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate112
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate112At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vneg_17") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vneg_18") :
    ∃ t, WriteStep (model rest) b (widthCandidate112 rows).surfaceBody "candidate_vneg_18" rows s t := by
  let next := runCandidate112 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate112 rest rows s b r0 fit capacity⟩,
    frameCandidate112 rest rows s⟩

theorem stepCandidate112 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate112.surfaceBody "candidate_vneg_18" 98304 s t := by
  rw [←widthCandidate112_exact]
  exact stepCandidate112At rest b 98304 s (fit "candidate_vneg_17" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_18" 98304 (by decide))

#axiomsClean stepCandidate112At
#axiomsClean stepCandidate112
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
