import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate152
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate152At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vneg_21") (r1 : 32 ≤ b "candidate_vsum_21") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vadd_22") :
    ∃ t, WriteStep (model rest) b (widthCandidate152 rows).surfaceBody "candidate_vadd_22" rows s t := by
  let next := runCandidate152 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate152 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate152 rest rows s⟩

theorem stepCandidate152 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate152.surfaceBody "candidate_vadd_22" 32 s t := by
  rw [←widthCandidate152_exact]
  exact stepCandidate152At rest b 32 s (fit "candidate_vneg_21" 32 (by decide)) (fit "candidate_vsum_21" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_22" 32 (by decide))

#axiomsClean stepCandidate152At
#axiomsClean stepCandidate152
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
