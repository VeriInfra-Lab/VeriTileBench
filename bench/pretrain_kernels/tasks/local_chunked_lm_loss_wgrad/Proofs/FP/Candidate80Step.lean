import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate80
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate80At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vadd_14") (r1 : 96 ≤ b "candidate_vmax_6_index") (r2 : 96 ≤ b "candidate_vadd_13") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vscatter_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate80 rows).surfaceBody "candidate_vscatter_3" rows s t := by
  let next := runCandidate80 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate80 rest rows s b r0 r1 r2 fit capacity⟩,
    frameCandidate80 rest rows s⟩

theorem stepCandidate80 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate80.surfaceBody "candidate_vscatter_3" 98304 s t := by
  rw [←widthCandidate80_exact]
  exact stepCandidate80At rest b 98304 s (fit "candidate_vadd_14" 98304 (by decide)) (fit "candidate_vmax_6_index" 96 (by decide)) (fit "candidate_vadd_13" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vscatter_3" 98304 (by decide))

#axiomsClean stepCandidate80At
#axiomsClean stepCandidate80
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
