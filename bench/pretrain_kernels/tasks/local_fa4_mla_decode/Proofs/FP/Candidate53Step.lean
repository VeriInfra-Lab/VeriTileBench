import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate53
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate53At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
     (fit : rows ≤ 1) (capacity : rows ≤ b "candidate_vadd_7") :
    ∃ t, WriteStep (model rest) b (widthCandidate53 rows).surfaceBody "candidate_vadd_7" rows s t := by
  let next := runCandidate53 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate53 rest rows s b  fit capacity⟩,
    frameCandidate53 rest rows s⟩

theorem stepCandidate53 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate53.surfaceBody "candidate_vadd_7" 1 s t := by
  rw [←widthCandidate53_exact]
  exact stepCandidate53At rest b 1 s  (Nat.le_refl _) (fit "candidate_vadd_7" 1 (by decide))

#axiomsClean stepCandidate53At
#axiomsClean stepCandidate53
end
end VeriTile.Triton.FP.FA4MLA.Decode
