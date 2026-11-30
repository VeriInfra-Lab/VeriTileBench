import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.ReferenceBody.Base

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.ReferenceBody.Part7
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers
private theorem leaf700 (M : Algebra Word) : Transfers M former caps (part 700 15) := by
  prove_bound_transfer capacities
private theorem leaf715 (M : Algebra Word) : Transfers M former caps (part 715 15) := by
  prove_bound_transfer capacities
private theorem leaf730 (M : Algebra Word) : Transfers M former caps (part 730 10) := by
  prove_bound_transfer capacities
private theorem layout : part 700 15 ++ (part 715 15 ++ (part 730 10)) = part 700 40 := rfl
theorem bounded (M : Algebra Word) : Transfers M former caps (part 700 40) :=
  layout ▸ (append (leaf700 M) (append (leaf715 M) (leaf730 M)))
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.ReferenceBody.Part7
