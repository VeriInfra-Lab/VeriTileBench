import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate64
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate64At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_10") (r1 : 96 ≤ b "candidate_vmax_6_value") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vsub_19") :
    ∃ t, WriteStep (model rest) b (widthCandidate64 rows).surfaceBody "candidate_vsub_19" rows s t := by
  let next := runCandidate64 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate64 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate64 rest rows s⟩

theorem stepCandidate64 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate64.surfaceBody "candidate_vsub_19" 98304 s t := by
  rw [←widthCandidate64_exact]
  exact stepCandidate64At rest b 98304 s (fit "candidate_vto_copy_10" 98304 (by decide)) (fit "candidate_vmax_6_value" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_19" 98304 (by decide))

#axiomsClean stepCandidate64At
#axiomsClean stepCandidate64
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
