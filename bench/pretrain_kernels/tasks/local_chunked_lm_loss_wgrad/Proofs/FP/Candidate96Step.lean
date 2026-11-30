import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate96
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate96At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vsub_21") (r1 : 96 ≤ b "candidate_vlog_6") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsub_22") :
    ∃ t, WriteStep (model rest) b (widthCandidate96 rows).surfaceBody "candidate_vsub_22" rows s t := by
  let next := runCandidate96 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate96 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate96 rest rows s⟩

theorem stepCandidate96 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate96.surfaceBody "candidate_vsub_22" 96 s t := by
  rw [←widthCandidate96_exact]
  exact stepCandidate96At rest b 96 s (fit "candidate_vsub_21" 96 (by decide)) (fit "candidate_vlog_6" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_22" 96 (by decide))

#axiomsClean stepCandidate96At
#axiomsClean stepCandidate96
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
