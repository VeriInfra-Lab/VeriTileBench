import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate37
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate37At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_3") (r1 : 96 ≤ b "candidate_vmax_3_value") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vsub_6") :
    ∃ t, WriteStep (model rest) b (widthCandidate37 rows).surfaceBody "candidate_vsub_6" rows s t := by
  let next := runCandidate37 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate37 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate37 rest rows s⟩

theorem stepCandidate37 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate37.surfaceBody "candidate_vsub_6" 98304 s t := by
  rw [←widthCandidate37_exact]
  exact stepCandidate37At rest b 98304 s (fit "candidate_vto_copy_3" 98304 (by decide)) (fit "candidate_vmax_3_value" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_6" 98304 (by decide))

#axiomsClean stepCandidate37At
#axiomsClean stepCandidate37
end
end VeriTile.Triton.FP.ChunkedLM
