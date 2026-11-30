import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate91
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate91At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 96 ≤ b "candidate_vgather_10") (r1 : 96 ≤ b "candidate_vmax_7_value") (fit : rows ≤ 96) (capacity : rows ≤ b "candidate_vsub_21") :
    ∃ t, WriteStep (model rest) b (widthCandidate91 rows).surfaceBody "candidate_vsub_21" rows s t := by
  let next := runCandidate91 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate91 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate91 rest rows s⟩

theorem stepCandidate91 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate91.surfaceBody "candidate_vsub_21" 96 s t := by
  rw [←widthCandidate91_exact]
  exact stepCandidate91At rest b 96 s (fit "candidate_vgather_10" 96 (by decide)) (fit "candidate_vmax_7_value" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_21" 96 (by decide))

#axiomsClean stepCandidate91At
#axiomsClean stepCandidate91
end
end VeriTile.Triton.FP.ChunkedLM.DX
