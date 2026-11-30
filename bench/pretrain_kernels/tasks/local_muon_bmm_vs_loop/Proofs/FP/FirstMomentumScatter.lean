import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.FirstMomentum

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.FirstMomentum

open VeriTile Triton FP FP.Structural

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

def scatterCode (width : Nat) : ComputeKernel :=
  let vlerp_ptr : RegionName := "vlerp"
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  triton {
    r1_z = tl.arange($(width))
    r1_value = tl.where((((r1_z / $(32768)) % $(4)) == $(0)), tl.load($(vlerp_ptr) + ((((r1_z / $(128)) % $(256)) * $(128)) + (r1_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(width)])
    tl.store($(vselect_scatter_ptr) + r1_z, r1_value)
  }

theorem scatter_source : (scatterCode 131072).surfaceBody = StageSources.originalStages[1]! := rfl

def runScatter {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α) :
    {t : State α // run M (scatterCode width).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, numericEq]
  rfl

theorem scatter_safe {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α)
    (bounds : RegionName → Nat) (input : 32768 ≤ bounds "vlerp")
    (output : width ≤ bounds "vselect_scatter") :
    Safety.traceSafeList M bounds (scatterCode width).surfaceBody s := by
  simp [scatterCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, numericEq,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le output
    | refine Nat.lt_of_lt_of_le ?_ input
      omega

theorem scatter_frame {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "vselect_scatter" ∨ width ≤ i) :
    (runScatter M width s).val.mem r i = s.mem r i := by
  simp only [runScatter]
  exact DenseRoundtrip.dense_frame width "vselect_scatter" _ _ r i outside

theorem scatter_copy {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α)
    (i : Nat) (inside : i < width) (first : i < 32768)
    (copyCast : ∀ (p : Option ComputeDType) (x : α), M.cast p .bf16 .bf16 x = x) :
    (runScatter M width s).val.mem "vselect_scatter" i =
      Cell.mk .bf16 ((s.mem "vlerp" i).read .bf16) := by
  have group : i / 32768 % 4 = 0 := by omega
  have address : i / 128 % 256 * 128 + i % 128 = i := by omega
  simp only [runScatter]
  rw [PointwiseScratch.dense_at width "vselect_scatter" _ _ _ inside]
  dsimp only
  simp [group, address, copyCast]

theorem scatter_initial_other {α : Type} [Inhabited α] (M : Algebra α) (width : Nat)
    (s : State α) (i : Nat) (inside : i < width) (total : width ≤ 131072)
    (later : 32768 ≤ i)
    (copyCast : ∀ (p : Option ComputeDType) (x : α), M.cast p .bf16 .bf16 x = x) :
    ((runScatter M width s).val.mem "vselect_scatter" i).read .bf16 =
      M.cast none .real .bf16 (M.literal none .real 0.0) := by
  have iFits := inside.trans_le total
  have other : i / 32768 % 4 ≠ 0 := by omega
  simp only [runScatter]
  rw [PointwiseScratch.dense_at width "vselect_scatter" _ _ _ inside]
  dsimp only
  simp [other, copyCast, Cell.read_same]

#axiomsClean scatter_initial_other

#axiomsClean scatter_source
#axiomsClean scatter_safe
#axiomsClean scatter_frame
#axiomsClean scatter_copy

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.FirstMomentum
