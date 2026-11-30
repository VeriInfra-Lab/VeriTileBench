import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate63
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate63At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vneg_10") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vneg_11") :
    ∃ t, WriteStep (model rest) b (widthCandidate63 rows).surfaceBody "candidate_vneg_11" rows s t := by
  let next := runCandidate63 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate63 rest rows s b r0 fit capacity⟩,
    frameCandidate63 rest rows s⟩

theorem stepCandidate63 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate63.surfaceBody "candidate_vneg_11" 96 s t := by
  rw [←widthCandidate63_exact]
  exact stepCandidate63At rest b 96 s (fit "candidate_vneg_10" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vneg_11" 96 (by decide))

#axiomsClean stepCandidate63At
#axiomsClean stepCandidate63
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
