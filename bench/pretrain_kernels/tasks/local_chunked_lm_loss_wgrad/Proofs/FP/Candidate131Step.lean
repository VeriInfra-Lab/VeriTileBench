import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate131
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate131At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vto_copy_18") (r1 : 32 ≤ b "candidate_vmax_8_value") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vsub_24") :
    ∃ t, WriteStep (model rest) b (widthCandidate131 rows).surfaceBody "candidate_vsub_24" rows s t := by
  let next := runCandidate131 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate131 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate131 rest rows s⟩

theorem stepCandidate131 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate131.surfaceBody "candidate_vsub_24" 32768 s t := by
  rw [←widthCandidate131_exact]
  exact stepCandidate131At rest b 32768 s (fit "candidate_vto_copy_18" 32768 (by decide)) (fit "candidate_vmax_8_value" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_24" 32768 (by decide))

#axiomsClean stepCandidate131At
#axiomsClean stepCandidate131
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
