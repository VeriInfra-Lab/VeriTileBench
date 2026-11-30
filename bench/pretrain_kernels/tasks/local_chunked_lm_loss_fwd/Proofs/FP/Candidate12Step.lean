import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate12
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate12At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vgather") (r1 : 96 ≤ b "candidate_vmax_1_value") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsub_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate12 rows).surfaceBody "candidate_vsub_1" rows s t := by
  let next := runCandidate12 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate12 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate12 rest rows s⟩

theorem stepCandidate12 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate12.surfaceBody "candidate_vsub_1" 96 s t := by
  rw [←widthCandidate12_exact]
  exact stepCandidate12At rest b 96 s (fit "candidate_vgather" 96 (by decide)) (fit "candidate_vmax_1_value" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_1" 96 (by decide))

#axiomsClean stepCandidate12At
#axiomsClean stepCandidate12
end
end VeriTile.Triton.FP.ChunkedLM
