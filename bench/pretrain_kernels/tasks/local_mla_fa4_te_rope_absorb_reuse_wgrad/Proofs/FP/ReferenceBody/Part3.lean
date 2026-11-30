import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.ReferenceBody.Base

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceBody.Part3
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers
private theorem leaf300 (M : Algebra Word) : Transfers M former caps (part 300 15) := by
  prove_bound_transfer capacities
private theorem leaf315 (M : Algebra Word) : Transfers M former caps (part 315 15) := by
  prove_bound_transfer capacities
private theorem leaf330 (M : Algebra Word) : Transfers M former caps (part 330 15) := by
  prove_bound_transfer capacities
private theorem leaf345 (M : Algebra Word) : Transfers M former caps (part 345 15) := by
  prove_bound_transfer capacities
private theorem leaf360 (M : Algebra Word) : Transfers M former caps (part 360 15) := by
  prove_bound_transfer capacities
private theorem leaf375 (M : Algebra Word) : Transfers M former caps (part 375 15) := by
  prove_bound_transfer capacities
private theorem leaf390 (M : Algebra Word) : Transfers M former caps (part 390 10) := by
  prove_bound_transfer capacities
private theorem layout : part 300 15 ++ (part 315 15 ++ (part 330 15 ++ (part 345 15 ++ (part 360 15 ++ (part 375 15 ++ (part 390 10)))))) = part 300 100 := rfl
theorem bounded (M : Algebra Word) : Transfers M former caps (part 300 100) :=
  layout ▸ (append (leaf300 M) (append (leaf315 M) (append (leaf330 M) (append (leaf345 M) (append (leaf360 M) (append (leaf375 M) (leaf390 M)))))))
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceBody.Part3
