import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate36
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate36At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vscatter") (r1 : 96 ≤ b "candidate_vmax_5_index") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vgather_6") :
    ∃ t, WriteStep (model rest) b (widthCandidate36 rows).surfaceBody "candidate_vgather_6" rows s t := by
  let next := runCandidate36 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate36 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate36 rest rows s⟩

theorem stepCandidate36 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate36.surfaceBody "candidate_vgather_6" 96 s t := by
  rw [←widthCandidate36_exact]
  exact stepCandidate36At rest b 96 s (fit "candidate_vscatter" 98304 (by decide)) (fit "candidate_vmax_5_index" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vgather_6" 96 (by decide))

#axiomsClean stepCandidate36At
#axiomsClean stepCandidate36
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
