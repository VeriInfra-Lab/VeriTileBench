import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate137
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate137At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vsub_25") (r1 : 32 ≤ b "candidate_vlog_7") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vsub_26") :
    ∃ t, WriteStep (model rest) b (widthCandidate137 rows).surfaceBody "candidate_vsub_26" rows s t := by
  let next := runCandidate137 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate137 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate137 rest rows s⟩

theorem stepCandidate137 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate137.surfaceBody "candidate_vsub_26" 32 s t := by
  rw [←widthCandidate137_exact]
  exact stepCandidate137At rest b 32 s (fit "candidate_vsub_25" 32 (by decide)) (fit "candidate_vlog_7" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_26" 32 (by decide))

#axiomsClean stepCandidate137At
#axiomsClean stepCandidate137
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
