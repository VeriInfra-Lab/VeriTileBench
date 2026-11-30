import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate130
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate130At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 32 ≤ b "candidate_vgather_13") (r1 : 32 ≤ b "candidate_vmax_8_value") (fit : rows ≤ 32) (capacity : rows ≤ b "candidate_vsub_25") :
    ∃ t, WriteStep (model rest) b (widthCandidate130 rows).surfaceBody "candidate_vsub_25" rows s t := by
  let next := runCandidate130 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate130 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate130 rest rows s⟩

theorem stepCandidate130 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate130.surfaceBody "candidate_vsub_25" 32 s t := by
  rw [←widthCandidate130_exact]
  exact stepCandidate130At rest b 32 s (fit "candidate_vgather_13" 32 (by decide)) (fit "candidate_vmax_8_value" 32 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_25" 32 (by decide))

#axiomsClean stepCandidate130At
#axiomsClean stepCandidate130
end
end VeriTile.Triton.FP.ChunkedLM.DX
