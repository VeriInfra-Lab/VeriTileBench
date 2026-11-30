import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate54
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate54At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 1 ≤ b "candidate_vadd_7") (fit : rows ≤ 1) (capacity : rows ≤ b "candidate_vsub_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate54 rows).surfaceBody "candidate_vsub_3" rows s t := by
  let next := runCandidate54 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate54 rest rows s b r0 fit capacity⟩,
    frameCandidate54 rest rows s⟩

theorem stepCandidate54 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate54.surfaceBody "candidate_vsub_3" 1 s t := by
  rw [←widthCandidate54_exact]
  exact stepCandidate54At rest b 1 s (fit "candidate_vadd_7" 1 (by decide)) (Nat.le_refl _) (fit "candidate_vsub_3" 1 (by decide))

#axiomsClean stepCandidate54At
#axiomsClean stepCandidate54
end
end VeriTile.Triton.FP.FA4MLA.Decode
