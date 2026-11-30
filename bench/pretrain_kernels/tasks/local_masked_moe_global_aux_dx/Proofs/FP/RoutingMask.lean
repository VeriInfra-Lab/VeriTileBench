import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RoutingCode
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleInputs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Routing

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open DenseBool (code indices prepared)
open CounterexampleWords

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

private theorem flattenSmall (i : Fin 32) : i.val / 8 % 4 * 8 + i.val % 8 = i.val := by
  have size := i.isLt
  omega

private theorem flattenLarge (i : Fin 512) : i.val / 16 % 32 * 16 + i.val % 16 = i.val := by
  have size := i.isLt
  omega

private theorem groupRow (i : Fin 512) : i.val / 16 % 32 = i.val / 16 := by
  have size := i.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem inactive_rows {α : Type} [Inhabited α] (stem : String) (group : Bool) (input out : RegionName)
    (M : Algebra α) (b : RegionName → Nat) (s : State α) (lower : 4 ≤ b input) (upper : 32 ≤ b out)
    (words : ∀ i < 4, s.mem input i = Cell.mk .int (CounterexampleInputs.lengthOf group i)) :
    ∃ t, Trace M b (code 32 stem (gateExpr stem input) out) s t ∧ Frames [(out, 32)] s t ∧
      ∀ i : Fin 32, t.mem out i.val = Cell.mk .bool (!(active group i.val)) := by
  have reads : evalOp M none (gateExpr stem input) (prepared 32 stem s) =
      some (fun i => !(active group i.1.val)) := by
    simp [gateExpr, blockOffset, blockNumber, indices, prepared, evalOp_unfold,
      State.setReg, numeric, numericLe, bop, Region.cast, integralMod, Broadcast.leftIndex,
      Broadcast.rightIndex]
    funext i
    have idx : i.1.val / 8 % 4 < 4 := Nat.mod_lt _ (by decide)
    change decide ((s.mem input (i.1.val / 8 % 4)).read .int ≤ (i.1.val : Int) % 8) =
      !(active group i.1.val)
    rw [words _ idx, Cell.read_same]
    apply Bool.eq_iff_iff.mpr
    simp only [active, CounterexampleInputs.lengthOf,
      Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
    change ((↑((lengths group).getD (i.1.val / 8 % 4) 0) : Int) ≤ ↑(i.1.val % 8)) ↔ _
    simp [Bool.not_eq_true, decide_eq_false_iff_not]
    exact Int.ofNat_le (m := (lengths group).getD (i.1.val / 8 % 4) 0) (n := i.1.val % 8)
  have checked : Safety.safeOp M none b (prepared 32 stem s) (gateExpr stem input) := by
    simp [gateExpr, blockOffset, blockNumber, indices, prepared, evalOp_unfold, State.setReg,
      Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
      numeric, bop, Region.cast, integralMod, Broadcast.leftIndex, Broadcast.rightIndex]
    intro i
    exact (Nat.mod_lt _ (by decide : 0 < 4)).trans_le lower
  exact DenseBool.execute 32 stem (gateExpr stem input) out M b s _ reads checked upper

theorem present_rows {α : Type} [Inhabited α] (stem : String) (input out : RegionName)
    (M : Algebra α) (b : RegionName → Nat) (s : State α) (lower : 512 ≤ b input) (upper : 512 ≤ b out)
    (words : ∀ i : Fin 512, s.mem input i.val =
      Cell.mk .int (if selected (i.val / 16) (i.val % 16) then 1 else 0)) :
    ∃ t, Trace M b (code 512 stem (presentExpr stem input) out) s t ∧ Frames [(out, 512)] s t ∧
      ∀ i : Fin 512, t.mem out i.val = Cell.mk .bool (selected (i.val / 16) (i.val % 16)) := by
  have reads : evalOp M none (presentExpr stem input) (prepared 512 stem s) =
      some (fun i => selected (i.1.val / 16) (i.1.val % 16)) := by
    simp [presentExpr, blockedAddress, blockOffset, blockNumber, indices, prepared, evalOp_unfold,
      State.setReg, numeric, numericEq, bop, Region.cast, integralMod, Broadcast.leftIndex,
      Broadcast.rightIndex]
    funext i
    change (!decide ((s.mem input (i.1.val / 16 % 32 * 16 + i.1.val % 16)).read .int = 0)) =
      selected (i.1.val / 16) (i.1.val % 16)
    rw [flattenLarge i.1, words i.1, Cell.read_same]
    cases selected (i.1.val / 16) (i.1.val % 16) <;> rfl
  have checked : Safety.safeOp M none b (prepared 512 stem s) (presentExpr stem input) := by
    simp [presentExpr, blockedAddress, blockOffset, blockNumber, indices, prepared, evalOp_unfold,
      State.setReg, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive, numeric, bop, Region.cast, integralMod, Broadcast.leftIndex, Broadcast.rightIndex]
    intro i
    rw [flattenLarge i]
    exact i.isLt.trans_le lower
  exact DenseBool.execute 512 stem (presentExpr stem input) out M b s _ reads checked upper

theorem active_rows {α : Type} [Inhabited α] (stem : String) (group : Bool) (input out : RegionName)
    (M : Algebra α) (b : RegionName → Nat) (s : State α) (lower : 32 ≤ b input) (upper : 32 ≤ b out)
    (words : ∀ i : Fin 32, s.mem input i.val = Cell.mk .bool (!(active group i.val))) :
    ∃ t, Trace M b (code 32 stem (activeExpr stem input) out) s t ∧ Frames [(out, 32)] s t ∧
      ∀ i : Fin 32, t.mem out i.val = Cell.mk .bool (active group i.val) := by
  have reads : evalOp M none (activeExpr stem input) (prepared 32 stem s) =
      some (fun i => active group i.1.val) := by
    simp [activeExpr, blockedAddress, blockOffset, blockNumber, indices, prepared, evalOp_unfold,
      State.setReg, numeric, bop, Region.cast, integralMod, Broadcast.leftIndex, Broadcast.rightIndex]
    funext i
    rw [flattenSmall i.1, words i.1, Cell.read_same]
    simp
  have checked : Safety.safeOp M none b (prepared 32 stem s) (activeExpr stem input) := by
    simp [activeExpr, blockedAddress, blockOffset, blockNumber, indices, prepared, evalOp_unfold,
      State.setReg, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive, numeric, bop, Region.cast, integralMod, Broadcast.leftIndex, Broadcast.rightIndex]
    intro i
    rw [flattenSmall i]
    exact i.isLt.trans_le lower
  exact DenseBool.execute 32 stem (activeExpr stem input) out M b s _ reads checked upper

theorem routing_mask {α : Type} [Inhabited α] (stem : String) (group : Bool)
    (presentRegion activeRegion out : RegionName) (M : Algebra α)
    (b : RegionName → Nat) (s : State α) (presentFit : 512 ≤ b presentRegion)
    (activeFit : 32 ≤ b activeRegion) (outFit : 512 ≤ b out)
    (present : ∀ i : Fin 512, s.mem presentRegion i.val = Cell.mk .bool (selected (i.val / 16) (i.val % 16)))
    (enabled : ∀ i : Fin 32, s.mem activeRegion i.val = Cell.mk .bool (active group i.val)) :
    ∃ t, Trace M b (code 512 stem (maskExpr stem presentRegion activeRegion) out) s t ∧
      Frames [(out, 512)] s t ∧ ∀ i : Fin 512, t.mem out i.val =
        Cell.mk .bool (active group (i.val / 16) && selected (i.val / 16) (i.val % 16)) := by
  have reads : evalOp M none (maskExpr stem presentRegion activeRegion) (prepared 512 stem s) =
      some (fun i => active group (i.1.val / 16) && selected (i.1.val / 16) (i.1.val % 16)) := by
    simp [maskExpr, blockedAddress, blockOffset, blockNumber, indices, prepared, evalOp_unfold,
      State.setReg, numeric, bop, Region.cast, integralMod, Broadcast.leftIndex, Broadcast.rightIndex]
    funext i
    have inside := i.1.isLt
    let row : Fin 32 := ⟨i.1.val / 16, by omega⟩
    change ((s.mem presentRegion (i.1.val / 16 % 32 * 16 + i.1.val % 16)).read .bool &&
      (s.mem activeRegion (i.1.val / 16 % 32)).read .bool) = _
    rw [flattenLarge i.1, groupRow i.1, present i.1, Cell.read_same]
    change (selected (i.1.val / 16) (i.1.val % 16) && (s.mem activeRegion row.val).read .bool) =
      (active group (i.1.val / 16) && selected (i.1.val / 16) (i.1.val % 16))
    rw [enabled row, Cell.read_same, Bool.and_comm]
  have checked : Safety.safeOp M none b (prepared 512 stem s) (maskExpr stem presentRegion activeRegion) := by
    simp [maskExpr, blockedAddress, blockOffset, blockNumber, indices, prepared, evalOp_unfold,
      State.setReg, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive, numeric, bop, Region.cast, integralMod, Broadcast.leftIndex, Broadcast.rightIndex]
    constructor
    · intro i
      rw [flattenLarge i]
      exact i.isLt.trans_le presentFit
    · intro i
      exact (Nat.mod_lt _ (by decide : 0 < 32)).trans_le activeFit
  exact DenseBool.execute 512 stem (maskExpr stem presentRegion activeRegion) out M b s _ reads checked outFit

#axiomsClean inactive_rows
#axiomsClean present_rows
#axiomsClean active_rows
#axiomsClean routing_mask

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Routing
