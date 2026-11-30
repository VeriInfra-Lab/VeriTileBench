import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate168
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate168At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 65536 ≤ b "candidate_vadd_27") (fit : rows ≤ 65536) (capacity : rows ≤ b "candidate_vto_copy_22") :
    ∃ t, WriteStep (model rest) b (widthCandidate168 rows).surfaceBody "candidate_vto_copy_22" rows s t := by
  let next := runCandidate168 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate168 rest rows s b r0 fit capacity⟩,
    frameCandidate168 rest rows s⟩

theorem stepCandidate168 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate168.surfaceBody "candidate_vto_copy_22" 65536 s t := by
  rw [←widthCandidate168_exact]
  exact stepCandidate168At rest b 65536 s (fit "candidate_vadd_27" 65536 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_22" 65536 (by decide))

#axiomsClean stepCandidate168At
#axiomsClean stepCandidate168
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
