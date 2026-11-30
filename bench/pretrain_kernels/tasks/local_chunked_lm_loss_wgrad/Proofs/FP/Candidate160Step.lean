import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate160
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate160At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vgather_15") (r1 : 32 ≤ b "candidate_vadd_22") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vadd_25") :
    ∃ t, WriteStep (model rest) b (widthCandidate160 rows).surfaceBody "candidate_vadd_25" rows s t := by
  let next := runCandidate160 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate160 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate160 rest rows s⟩

theorem stepCandidate160 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate160.surfaceBody "candidate_vadd_25" 32 s t := by
  rw [←widthCandidate160_exact]
  exact stepCandidate160At rest b 32 s (fit "candidate_vgather_15" 32 (by decide)) (fit "candidate_vadd_22" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_25" 32 (by decide))

#axiomsClean stepCandidate160At
#axiomsClean stepCandidate160
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
