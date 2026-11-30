import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate86
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate86At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 98304 ≤ b "candidate_vto_copy_14") (r1 : 96 ≤ b "candidate_vmax_7_value") (fit : rows ≤ 98304) (capacity : rows ≤ b "candidate_vsub_20") :
    ∃ t, WriteStep (model rest) b (widthCandidate86 rows).surfaceBody "candidate_vsub_20" rows s t := by
  let next := runCandidate86 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate86 rest rows s b r0 r1 fit capacity⟩,
    frameCandidate86 rest rows s⟩

theorem stepCandidate86 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate86.surfaceBody "candidate_vsub_20" 98304 s t := by
  rw [←widthCandidate86_exact]
  exact stepCandidate86At rest b 98304 s (fit "candidate_vto_copy_14" 98304 (by decide)) (fit "candidate_vmax_7_value" 96 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_20" 98304 (by decide))

#axiomsClean stepCandidate86At
#axiomsClean stepCandidate86
end
end VeriTile.Triton.FP.ChunkedLM.DX
