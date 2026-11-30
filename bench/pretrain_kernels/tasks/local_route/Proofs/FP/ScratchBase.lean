import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ScratchBase
import VeriTile.Triton.Float.StructuralSafetyLoops

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
noncomputable section

abbrev readIndex := StableTopKScratch.readIndex
abbrev Agree := @StableTopKScratch.Agree

def model {α : Type} (rest : Algebra α) (eq lt : α→α→Bool) : Algebra α :=
  {rest with
    fp32Load := id
    compareEq := fun p d=>if d=.real then some eq else rest.compareEq p d
    compareLt := fun p d=>if d=.real then some lt else rest.compareLt p d}

@[simp] theorem load_identity {α : Type} (rest : Algebra α) (eq lt : α→α→Bool) :
    (model rest eq lt).fp32Load=id := rfl

theorem comparison_eq {α : Type} (rest : Algebra α) (eq lt : α→α→Bool)
    (p : Option ComputeDType) : (model rest eq lt).compareEq p .real = some eq := rfl

theorem comparison_lt {α : Type} (rest : Algebra α) (eq lt : α→α→Bool)
    (p : Option ComputeDType) : (model rest eq lt).compareLt p .real = some lt := rfl

theorem address_bound (z i : Nat) : readIndex 128 256 z i<32768 := by
  have h1 := Nat.mod_lt (z/128) (by decide : 0<256)
  have h2 := Nat.mod_lt i (by decide : 0<128)
  unfold readIndex StableTopKScratch.readIndex
  omega

#axiomsClean address_bound
end
end VeriTile.Triton.FP.RouterScratch
