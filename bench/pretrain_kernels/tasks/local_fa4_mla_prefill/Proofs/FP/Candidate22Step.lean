import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate22
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 14000000

theorem stepCandidate22At (rest : Algebra Word) (b : RegionName→Nat) (rows : Nat) (s : State Word)
    (r0 : 131072 ≤ b "candidate_vadd_2") (fit : rows ≤ 131072) (capacity : rows ≤ b "candidate_vmul_1") :
    ∃ t, WriteStep (model rest) b (widthCandidate22 rows).surfaceBody "candidate_vmul_1" rows s t := by
  let next := runCandidate22 rest rows s
  exact ⟨next.val,⟨next.property,safeCandidate22 rest rows s b r0 fit capacity⟩,
    frameCandidate22 rest rows s⟩

theorem stepCandidate22 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate22.surfaceBody "candidate_vmul_1" 131072 s t := by
  rw [←widthCandidate22_exact]
  exact stepCandidate22At rest b 131072 s (fit "candidate_vadd_2" 131072 (by decide)) (Nat.le_refl _) (fit "candidate_vmul_1" 131072 (by decide))

#axiomsClean stepCandidate22At
#axiomsClean stepCandidate22
end
end VeriTile.Triton.FP.FA4MLA.Prefill
