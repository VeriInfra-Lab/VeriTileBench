import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate2
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate2At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 320 ≤ b "candidate_vgt") (fit : rows ≤ 320) (capacity : rows ≤ b "candidate_vto_copy") :
    ∃ t, WriteStep (model rest) b (widthCandidate2 rows).surfaceBody "candidate_vto_copy" rows s t := by
  let next := runCandidate2 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate2 rest rows s b r0 fit capacity⟩,
    frameCandidate2 rest rows s⟩

theorem stepCandidate2 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate2.surfaceBody "candidate_vto_copy" 320 s t := by
  rw [←widthCandidate2_exact]
  exact stepCandidate2At rest b 320 s (fit "candidate_vgt" 320 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy" 320 (by decide))

#axiomsClean stepCandidate2At
#axiomsClean stepCandidate2
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
