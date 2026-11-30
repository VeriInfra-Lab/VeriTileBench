import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.ReferenceBody.Base

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.ReferenceBody.Part6
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers
private theorem leaf600 (M : Algebra Word) : Transfers M former caps (part 600 15) := by
  prove_bound_transfer capacities
private theorem leaf615 (M : Algebra Word) : Transfers M former caps (part 615 15) := by
  prove_bound_transfer capacities
private theorem leaf630 (M : Algebra Word) : Transfers M former caps (part 630 15) := by
  prove_bound_transfer capacities
private theorem leaf645 (M : Algebra Word) : Transfers M former caps (part 645 15) := by
  prove_bound_transfer capacities
private theorem leaf660 (M : Algebra Word) : Transfers M former caps (part 660 15) := by
  prove_bound_transfer capacities
private theorem leaf675 (M : Algebra Word) : Transfers M former caps (part 675 15) := by
  prove_bound_transfer capacities
private theorem leaf690 (M : Algebra Word) : Transfers M former caps (part 690 10) := by
  prove_bound_transfer capacities
private theorem layout : part 600 15 ++ (part 615 15 ++ (part 630 15 ++ (part 645 15 ++ (part 660 15 ++ (part 675 15 ++ (part 690 10)))))) = part 600 100 := rfl
theorem bounded (M : Algebra Word) : Transfers M former caps (part 600 100) :=
  layout ▸ (append (leaf600 M) (append (leaf615 M) (append (leaf630 M) (append (leaf645 M) (append (leaf660 M) (append (leaf675 M) (leaf690 M)))))))
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.ReferenceBody.Part6
