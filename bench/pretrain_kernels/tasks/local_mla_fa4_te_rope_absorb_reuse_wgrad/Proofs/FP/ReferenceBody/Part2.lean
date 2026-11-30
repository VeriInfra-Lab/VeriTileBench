import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.ReferenceBody.Base

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceBody.Part2
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers
private theorem leaf200 (M : Algebra Word) : Transfers M former caps (part 200 15) := by
  prove_bound_transfer capacities
private theorem leaf215 (M : Algebra Word) : Transfers M former caps (part 215 15) := by
  prove_bound_transfer capacities
private theorem leaf230 (M : Algebra Word) : Transfers M former caps (part 230 15) := by
  prove_bound_transfer capacities
private theorem leaf245 (M : Algebra Word) : Transfers M former caps (part 245 15) := by
  prove_bound_transfer capacities
private theorem leaf260 (M : Algebra Word) : Transfers M former caps (part 260 15) := by
  prove_bound_transfer capacities
private theorem leaf275 (M : Algebra Word) : Transfers M former caps (part 275 15) := by
  prove_bound_transfer capacities
private theorem leaf290 (M : Algebra Word) : Transfers M former caps (part 290 10) := by
  prove_bound_transfer capacities
private theorem layout : part 200 15 ++ (part 215 15 ++ (part 230 15 ++ (part 245 15 ++ (part 260 15 ++ (part 275 15 ++ (part 290 10)))))) = part 200 100 := rfl
theorem bounded (M : Algebra Word) : Transfers M former caps (part 200 100) :=
  layout ▸ (append (leaf200 M) (append (leaf215 M) (append (leaf230 M) (append (leaf245 M) (append (leaf260 M) (append (leaf275 M) (leaf290 M)))))))
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.ReferenceBody.Part2
