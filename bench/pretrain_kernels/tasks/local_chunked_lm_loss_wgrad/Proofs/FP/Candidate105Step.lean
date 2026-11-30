import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate105
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate105At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_14") (r1 : 96 ≤ b "candidate_vmax_7_value") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vsub_23") :
    ∃ t, WriteStep (model rest) b (widthCandidate105 rows).surfaceBody "candidate_vsub_23" rows s t := by
  let next := runCandidate105 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate105 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate105 rest rows s⟩

theorem stepCandidate105 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate105.surfaceBody "candidate_vsub_23" 98304 s t := by
  rw [←widthCandidate105_exact]
  exact stepCandidate105At rest b 98304 s (fit "candidate_vto_copy_14" 98304 (by decide)) (fit "candidate_vmax_7_value" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_23" 98304 (by decide))

#axiomsClean stepCandidate105At
#axiomsClean stepCandidate105
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
