import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate138
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate138At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vsub_26") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vneg_19") :
    ∃ t, WriteStep (model rest) b (widthCandidate138 rows).surfaceBody "candidate_vneg_19" rows s t := by
  let next := runCandidate138 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate138 rest rows s b r0 fit capacity⟩,
    frameCandidate138 rest rows s⟩

theorem stepCandidate138 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate138.surfaceBody "candidate_vneg_19" 32 s t := by
  rw [←widthCandidate138_exact]
  exact stepCandidate138At rest b 32 s (fit "candidate_vsub_26" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_19" 32 (by decide))

#axiomsClean stepCandidate138At
#axiomsClean stepCandidate138
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
