import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate70
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate70At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_11") (r1 : 96 ≤ b "candidate_vsum_15") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vadd_10") :
    ∃ t, WriteStep (model rest) b (widthCandidate70 rows).surfaceBody "candidate_vadd_10" rows s t := by
  let next := runCandidate70 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate70 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate70 rest rows s⟩

theorem stepCandidate70 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate70.surfaceBody "candidate_vadd_10" 96 s t := by
  rw [←widthCandidate70_exact]
  exact stepCandidate70At rest b 96 s (fit "candidate_vneg_11" 96 (by decide)) (fit "candidate_vsum_15" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_10" 96 (by decide))

#axiomsClean stepCandidate70At
#axiomsClean stepCandidate70
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
