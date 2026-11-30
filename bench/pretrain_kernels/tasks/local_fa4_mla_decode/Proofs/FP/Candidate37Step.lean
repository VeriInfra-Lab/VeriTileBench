import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate37
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate37At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 2048 ≤ b "candidate_vadd_4") (fit : rows ≤ 2048) (capacity : rows ≤ b "candidate_vmul_2") :
    ∃ t, WriteStep (model rest) b (widthCandidate37 rows).surfaceBody "candidate_vmul_2" rows s t := by
  let next := runCandidate37 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate37 rest rows s b r0 fit capacity⟩,
    frameCandidate37 rest rows s⟩

theorem stepCandidate37 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate37.surfaceBody "candidate_vmul_2" 2048 s t := by
  rw [←widthCandidate37_exact]
  exact stepCandidate37At rest b 2048 s (fit "candidate_vadd_4" 2048 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_2" 2048 (by decide))

#axiomsClean stepCandidate37At
#axiomsClean stepCandidate37
end
end VeriTile.Triton.FP.FA4MLA.Decode
