import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate119
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate119At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vgather_12") (r1 : 96 ≤ b "candidate_vadd_16") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vadd_19") :
    ∃ t, WriteStep (model rest) b (widthCandidate119 rows).surfaceBody "candidate_vadd_19" rows s t := by
  let next := runCandidate119 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate119 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate119 rest rows s⟩

theorem stepCandidate119 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate119.surfaceBody "candidate_vadd_19" 96 s t := by
  rw [←widthCandidate119_exact]
  exact stepCandidate119At rest b 96 s (fit "candidate_vgather_12" 96 (by decide)) (fit "candidate_vadd_16" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_19" 96 (by decide))

#axiomsClean stepCandidate119At
#axiomsClean stepCandidate119
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
