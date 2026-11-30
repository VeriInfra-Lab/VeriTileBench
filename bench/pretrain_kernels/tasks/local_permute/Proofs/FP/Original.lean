import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Prefixes

namespace VeriTile.Triton.FP.PermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

attribute [local irreducible] runOriginal0 runOriginal1 in
theorem originalAt (rest : Algebra Word) (n : Nat) (positive : 0<n) (b : RegionName→Nat)
    (capacity : n≤524288) (source : 524288≤b "input0") (scratch : 524288≤b "vto_copy_1")
    (output : n≤b "out") :
    ∃ out, Trace (profile rest) b ((widthOriginal0 n).surfaceBody ++ (widthOriginal1 n).surfaceBody) sample out ∧
      out.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  let first := runOriginal0 rest n sample
  let last := runOriginal1 rest n first.val
  let selected : Fin n := ⟨0,positive⟩
  have offset : tokenAddress selected.val=0 := by simp [tokenAddress,selected]
  have left : Trace (profile rest) b (widthOriginal0 n).surfaceBody sample first.val :=
    ⟨first.property,safeOriginal0 rest n sample b source capacity (capacity.trans scratch)⟩
  have right : Trace (profile rest) b (widthOriginal1 n).surfaceBody first.val last.val :=
    ⟨last.property,safeOriginal1 rest n first.val b scratch capacity output⟩
  have middle : (first.val.mem "vto_copy_1" (tokenAddress selected.val)).read .bf16=store16 minus16 := by
    rw [offset]
    exact read_bfloat (readOriginal0 rest n sample selected (initialWord _))
  have final : last.val.mem "out" 0=Cell.mk .bf16 (store16 minus16) :=
    readOriginal1 rest n first.val selected (store16 minus16) middle
  exact ⟨last.val,left.concat right,final⟩

theorem executeOriginal (rest : Algebra Word) (b : RegionName→Nat) (size : Capacities b) :
    ∃ out, Trace (profile rest) b
      VeriTile.Bench.PretrainKernels.local_permute.Kernels.original.surfaceBody sample out ∧
      out.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  simpa only [original_source,widthOriginal0_exact,widthOriginal1_exact] using
    originalAt rest 524288 (by decide) b (by decide) size.input size.originalCast size.out

#axiomsClean originalAt
#axiomsClean executeOriginal
end
end VeriTile.Triton.FP.PermutePair
