import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate11
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate11At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vsum_10") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vlog_4") :
    ∃ t, WriteStep (model rest) b (widthCandidate11 rows).surfaceBody "candidate_vlog_4" rows s t := by
  let next := runCandidate11 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate11 rest rows s b r0 fit capacity⟩,
    frameCandidate11 rest rows s⟩

theorem stepCandidate11 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate11.surfaceBody "candidate_vlog_4" 96 s t := by
  rw [←widthCandidate11_exact]
  exact stepCandidate11At rest b 96 s (fit "candidate_vsum_10" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vlog_4" 96 (by decide))

#axiomsClean stepCandidate11At
#axiomsClean stepCandidate11
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
