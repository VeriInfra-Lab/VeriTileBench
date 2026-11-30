import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate131
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate131At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vsub_25") (r1 : 32 ≤ b "candidate_vlog_7") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vsub_26") :
    ∃ t, WriteStep (model rest) b (widthCandidate131 rows).surfaceBody "candidate_vsub_26" rows s t := by
  let next := runCandidate131 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate131 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate131 rest rows s⟩

theorem stepCandidate131 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate131.surfaceBody "candidate_vsub_26" 32 s t := by
  rw [←widthCandidate131_exact]
  exact stepCandidate131At rest b 32 s (fit "candidate_vsub_25" 32 (by decide)) (fit "candidate_vlog_7" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_26" 32 (by decide))

#axiomsClean stepCandidate131At
#axiomsClean stepCandidate131
end
end VeriTile.Triton.FP.ChunkedLM.DX
