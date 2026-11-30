import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate163
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate163At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32768 ≤ b "candidate_vscatter_7") (fit : rows ≤ 32768) (capacity : rows ≤ b "candidate_vto_copy_19") :
    ∃ t, WriteStep (model rest) b (widthCandidate163 rows).surfaceBody "candidate_vto_copy_19" rows s t := by
  let next := runCandidate163 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate163 rest rows s b r0 fit capacity⟩,
    frameCandidate163 rest rows s⟩

theorem stepCandidate163 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate163.surfaceBody "candidate_vto_copy_19" 32768 s t := by
  rw [←widthCandidate163_exact]
  exact stepCandidate163At rest b 32768 s (fit "candidate_vscatter_7" 32768 (by decide)) (Nat.le_refl _) (fit "candidate_vto_copy_19" 32768 (by decide))

#axiomsClean stepCandidate163At
#axiomsClean stepCandidate163
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
