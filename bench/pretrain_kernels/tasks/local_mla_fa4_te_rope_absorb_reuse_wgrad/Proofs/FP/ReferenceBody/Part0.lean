import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.ReferenceBody.Base

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceBody.Part0
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers
private theorem leaf0 (M : Algebra Word) : Transfers M former caps (part 0 15) := by
  prove_bound_transfer capacities
private theorem leaf15 (M : Algebra Word) : Transfers M former caps (part 15 15) := by
  prove_bound_transfer capacities
private theorem leaf30 (M : Algebra Word) : Transfers M former caps (part 30 15) := by
  prove_bound_transfer capacities
private theorem leaf45 (M : Algebra Word) : Transfers M former caps (part 45 15) := by
  prove_bound_transfer capacities
private theorem leaf60 (M : Algebra Word) : Transfers M former caps (part 60 15) := by
  prove_bound_transfer capacities
private theorem leaf75 (M : Algebra Word) : Transfers M former caps (part 75 15) := by
  prove_bound_transfer capacities
private theorem leaf90 (M : Algebra Word) : Transfers M former caps (part 90 10) := by
  prove_bound_transfer capacities
private theorem layout : part 0 15 ++ (part 15 15 ++ (part 30 15 ++ (part 45 15 ++ (part 60 15 ++ (part 75 15 ++ (part 90 10)))))) = part 0 100 := rfl
theorem bounded (M : Algebra Word) : Transfers M former caps (part 0 100) :=
  layout ▸ (append (leaf0 M) (append (leaf15 M) (append (leaf30 M) (append (leaf45 M) (append (leaf60 M) (append (leaf75 M) (leaf90 M)))))))
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceBody.Part0
