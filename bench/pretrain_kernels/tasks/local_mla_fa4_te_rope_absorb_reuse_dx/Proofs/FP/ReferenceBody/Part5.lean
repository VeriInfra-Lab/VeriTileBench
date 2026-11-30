import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.ReferenceBody.Base

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.ReferenceBody.Part5
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers
private theorem leaf500 (M : Algebra Word) : Transfers M former caps (part 500 15) := by
  prove_bound_transfer capacities
private theorem leaf515 (M : Algebra Word) : Transfers M former caps (part 515 15) := by
  prove_bound_transfer capacities
private theorem leaf530 (M : Algebra Word) : Transfers M former caps (part 530 15) := by
  prove_bound_transfer capacities
private theorem leaf545 (M : Algebra Word) : Transfers M former caps (part 545 15) := by
  prove_bound_transfer capacities
private theorem leaf560 (M : Algebra Word) : Transfers M former caps (part 560 15) := by
  prove_bound_transfer capacities
private theorem leaf575 (M : Algebra Word) : Transfers M former caps (part 575 15) := by
  prove_bound_transfer capacities
private theorem leaf590 (M : Algebra Word) : Transfers M former caps (part 590 10) := by
  prove_bound_transfer capacities
private theorem layout : part 500 15 ++ (part 515 15 ++ (part 530 15 ++ (part 545 15 ++ (part 560 15 ++ (part 575 15 ++ (part 590 10)))))) = part 500 100 := rfl
theorem bounded (M : Algebra Word) : Transfers M former caps (part 500 100) :=
  layout ▸ (append (leaf500 M) (append (leaf515 M) (append (leaf530 M) (append (leaf545 M) (append (leaf560 M) (append (leaf575 M) (leaf590 M)))))))
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.ReferenceBody.Part5
