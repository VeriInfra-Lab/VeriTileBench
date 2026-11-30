import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate10
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate10At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 128 ≤ b "candidate_vsub") (fit : rows ≤ 16384) (capacity : rows ≤ b "candidate_vgt") :
    ∃ t, WriteStep (model rest) b (widthCandidate10 rows).surfaceBody "candidate_vgt" rows s t := by
  let next := runCandidate10 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate10 rest rows s b r0 fit capacity⟩,
    frameCandidate10 rest rows s⟩

theorem stepCandidate10 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate10.surfaceBody "candidate_vgt" 16384 s t := by
  rw [←widthCandidate10_exact]
  exact stepCandidate10At rest b 16384 s (fit "candidate_vsub" 128 (by decide)) (Nat.le_refl _) (fit "candidate_vgt" 16384 (by decide))

#axiomsClean stepCandidate10At
#axiomsClean stepCandidate10
end
end VeriTile.Triton.FP.FA4MLA.Prefill
