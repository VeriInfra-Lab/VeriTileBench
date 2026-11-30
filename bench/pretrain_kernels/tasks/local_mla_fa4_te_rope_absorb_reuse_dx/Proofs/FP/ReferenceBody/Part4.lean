import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.ReferenceBody.Base

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.ReferenceBody.Part4
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers
private theorem leaf400 (M : Algebra Word) : Transfers M former caps (part 400 15) := by
  prove_bound_transfer capacities
private theorem leaf415 (M : Algebra Word) : Transfers M former caps (part 415 15) := by
  prove_bound_transfer capacities
private theorem leaf430 (M : Algebra Word) : Transfers M former caps (part 430 15) := by
  prove_bound_transfer capacities
private theorem leaf445 (M : Algebra Word) : Transfers M former caps (part 445 15) := by
  prove_bound_transfer capacities
private theorem leaf460 (M : Algebra Word) : Transfers M former caps (part 460 15) := by
  prove_bound_transfer capacities
private theorem leaf475 (M : Algebra Word) : Transfers M former caps (part 475 15) := by
  prove_bound_transfer capacities
private theorem leaf490 (M : Algebra Word) : Transfers M former caps (part 490 10) := by
  prove_bound_transfer capacities
private theorem layout : part 400 15 ++ (part 415 15 ++ (part 430 15 ++ (part 445 15 ++ (part 460 15 ++ (part 475 15 ++ (part 490 10)))))) = part 400 100 := rfl
theorem bounded (M : Algebra Word) : Transfers M former caps (part 400 100) :=
  layout ▸ (append (leaf400 M) (append (leaf415 M) (append (leaf430 M) (append (leaf445 M) (append (leaf460 M) (append (leaf475 M) (leaf490 M)))))))
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.ReferenceBody.Part4
