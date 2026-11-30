import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate133
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate133At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vexp_10") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vsum_19") :
    ∃ t, WriteStep (model rest) b (widthCandidate133 rows).surfaceBody "candidate_vsum_19" rows s t := by
  let next := runCandidate133 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate133 rest rows s b r0 fit capacity⟩,
    frameCandidate133 rest rows s⟩

theorem stepCandidate133 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate133.surfaceBody "candidate_vsum_19" 32 s t := by
  rw [←widthCandidate133_exact]
  exact stepCandidate133At rest b 32 s (fit "candidate_vexp_10" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vsum_19" 32 (by decide))

#axiomsClean stepCandidate133At
#axiomsClean stepCandidate133
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
