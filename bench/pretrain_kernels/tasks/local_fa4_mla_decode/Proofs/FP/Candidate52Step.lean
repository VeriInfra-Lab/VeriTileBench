import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate52
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate52At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 2048 ≤ b "candidate_vadd_6") (fit : rows ≤ 2048) (capacity : rows ≤ b "candidate_vmul_3") :
    ∃ t, WriteStep (model rest) b (widthCandidate52 rows).surfaceBody "candidate_vmul_3" rows s t := by
  let next := runCandidate52 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate52 rest rows s b r0 fit capacity⟩,
    frameCandidate52 rest rows s⟩

theorem stepCandidate52 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate52.surfaceBody "candidate_vmul_3" 2048 s t := by
  rw [←widthCandidate52_exact]
  exact stepCandidate52At rest b 2048 s (fit "candidate_vadd_6" 2048 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_3" 2048 (by decide))

#axiomsClean stepCandidate52At
#axiomsClean stepCandidate52
end
end VeriTile.Triton.FP.FA4MLA.Decode
