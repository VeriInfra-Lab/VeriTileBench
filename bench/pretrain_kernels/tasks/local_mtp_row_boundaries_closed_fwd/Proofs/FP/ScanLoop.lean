import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Range
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


def cumsumHead (n : Nat) : List ComputeStmt := (candidateCumsumWidth n).surfaceBody.take 2
def cumsumLoop (n : Nat) : List ComputeStmt :=
  match ((candidateCumsumWidth n).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _=>[]
def cumsumTail (n : Nat) : List ComputeStmt := (candidateCumsumWidth n).surfaceBody.drop 3

theorem cumsum_split (n : Nat) : (candidateCumsumWidth n).surfaceBody=
    cumsumHead n ++ [.forRangeDyn "r2_lane" (.constNat 0) (.constNat 127) (.constNat 1) (cumsumLoop n)] ++
      cumsumTail n := rfl

def cumsumExpected {α : Type} (n : Nat) (fits : n≤127) (flags : Lane→Bool) (cur : Nat) :
    Values α .int [n] := fun j=>Int.ofNat (scanPrefix flags ⟨j.1.val,j.1.isLt.trans_le fits⟩ cur)

structure CumsumReady {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (flags : Lane→Bool)
    (cur : Nat) (s : State α) : Prop where
  z : s.regs .nat [n] "r2_z"=some (fun j=>j.1.val)
  value : s.regs .int [n] "r2_value"=some (cumsumExpected n fits flags cur)
  input : ∀ i : Lane, (s.mem "candidate_vto_copy" i.val).read .int=(if flags i then 1 else 0)

def cumsumSetup {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (cumsumHead n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [cumsumHead,candidateCumsumWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl

theorem cumsum_setup_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) : Safety.traceSafeList M b (cumsumHead n) s := by
  simp [cumsumHead,candidateCumsumWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]

theorem cumsum_setup_ready {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (source : ∀ i : Lane, (s.mem "candidate_vto_copy" i.val).read .int=(if flags i then 1 else 0)) :
    CumsumReady n fits flags 0 (cumsumSetup n M s).val := by
  constructor
  · simp [cumsumSetup,State.setReg]
  · simp [cumsumSetup,State.setReg]
    funext j
    simp [cumsumExpected,scanPrefix,positionPrefix]
  · exact source

def cumsumStep {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (h : CumsumReady n fits flags cur s) :
    {t : State α // run M (cumsumLoop n) (s.setReg "r2_lane" .nat [] (fun _=>cur))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [cumsumLoop,candidateCumsumWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  rfl

theorem cumsum_step_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (inside : cur<127) (h : CumsumReady n fits flags cur s)
    (b : RegionName→Nat) (input : 127≤b "candidate_vto_copy") :
    Safety.traceSafeList M b (cumsumLoop n) (s.setReg "r2_lane" .nat [] (fun _=>cur)) := by
  simp [cumsumLoop,candidateCumsumWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  exact (Nat.mod_lt _ (by decide : 0<127)).trans_le input

theorem cumsum_step_ready {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (inside : cur<127) (h : CumsumReady n fits flags cur s) :
    CumsumReady n fits flags (cur+1) (cumsumStep n fits M s flags cur h).val := by
  constructor
  · simp [cumsumStep,State.setReg,h.z]
  · simp [cumsumStep,State.setReg,cumsumExpected]
    funext j
    have input := h.input (laneMod cur)
    change (s.mem "candidate_vto_copy" (cur%127)).read .int = (if flags (laneMod cur) then 1 else 0) at input
    simp only [bop,integralMod,Broadcast.leftIndex,Broadcast.rightIndex,input,scanPrefix_succ,Nat.cast_add]
    by_cases lc : cur≤j.1.val <;> cases flag : flags (laneMod cur) <;> simp [cumsumExpected,scanPrefix_succ,Nat.cast_add,lc,flag]
  · exact h.input

def cumsumStore {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CumsumReady n fits flags 127 s) :
    {t : State α // run M (cumsumTail n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [cumsumTail,candidateCumsumWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  rfl

theorem cumsum_store_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CumsumReady n fits flags 127 s) (b : RegionName→Nat) (out : n≤b "candidate_vcumsum") :
    Safety.traceSafeList M b (cumsumTail n) s := by
  simp [cumsumTail,candidateCumsumWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  intro j
  exact j.isLt.trans_le out

theorem cumsum_store_cell {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CumsumReady n fits flags 127 s) (j : Fin n) :
    (cumsumStore n fits M s flags h).val.mem "candidate_vcumsum" j.val=
      Cell.mk .int (Int.ofNat (scanPrefix flags ⟨j.val,j.isLt.trans_le fits⟩ 127)) := by
  simp only [cumsumStore]
  exact dense_at n "candidate_vcumsum" _ _ j.val j.isLt

theorem cumsum_store_frame {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CumsumReady n fits flags 127 s) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vcumsum") (n ≤ i)) :
    (cumsumStore n fits M s flags h).val.mem r i=s.mem r i := by
  simp only [cumsumStore]
  exact dense_frame n "candidate_vcumsum" _ _ r i outside

#axiomsClean cumsum_step_ready
#axiomsClean cumsum_step_safe
#axiomsClean cumsum_store_cell

end
end VeriTile.Triton.FP.MTPBoundary
