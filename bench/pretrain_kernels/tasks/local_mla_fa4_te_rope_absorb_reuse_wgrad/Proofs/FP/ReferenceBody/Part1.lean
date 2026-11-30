import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.ReferenceBody.Base

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceBody.Part1
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers
private theorem leaf100 (M : Algebra Word) : Transfers M former caps (part 100 15) := by
  prove_bound_transfer capacities
private theorem leaf115 (M : Algebra Word) : Transfers M former caps (part 115 15) := by
  prove_bound_transfer capacities
private theorem leaf130 (M : Algebra Word) : Transfers M former caps (part 130 15) := by
  prove_bound_transfer capacities
private theorem leaf145 (M : Algebra Word) : Transfers M former caps (part 145 15) := by
  prove_bound_transfer capacities
private theorem leaf160 (M : Algebra Word) : Transfers M former caps (part 160 15) := by
  prove_bound_transfer capacities
private theorem leaf175 (M : Algebra Word) : Transfers M former caps (part 175 15) := by
  prove_bound_transfer capacities
private theorem leaf190 (M : Algebra Word) : Transfers M former caps (part 190 10) := by
  prove_bound_transfer capacities
private theorem layout : part 100 15 ++ (part 115 15 ++ (part 130 15 ++ (part 145 15 ++ (part 160 15 ++ (part 175 15 ++ (part 190 10)))))) = part 100 100 := rfl
theorem bounded (M : Algebra Word) : Transfers M former caps (part 100 100) :=
  layout ▸ (append (leaf100 M) (append (leaf115 M) (append (leaf130 M) (append (leaf145 M) (append (leaf160 M) (append (leaf175 M) (leaf190 M)))))))
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceBody.Part1
