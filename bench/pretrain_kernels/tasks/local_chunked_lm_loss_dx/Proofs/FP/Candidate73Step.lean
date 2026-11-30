import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate73
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate73At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vneg_13") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vadd_12") :
    ∃ t, WriteStep (model rest) b (widthCandidate73 rows).surfaceBody "candidate_vadd_12" rows s t := by
  let next := runCandidate73 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate73 rest rows s b r0 fit capacity⟩,
    frameCandidate73 rest rows s⟩

theorem stepCandidate73 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate73.surfaceBody "candidate_vadd_12" 98304 s t := by
  rw [←widthCandidate73_exact]
  exact stepCandidate73At rest b 98304 s (fit "candidate_vneg_13" 98304 (by decide)) (Nat.le_refl _) (fit "candidate_vadd_12" 98304 (by decide))

#axiomsClean stepCandidate73At
#axiomsClean stepCandidate73
end
end VeriTile.Triton.FP.ChunkedLM.DX
