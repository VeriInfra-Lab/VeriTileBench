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


def secondSumHead (n : Nat) : List ComputeStmt := (candidateSecondSumWidth n).surfaceBody.take 2
def secondSumLoop (n : Nat) : List ComputeStmt :=
  match ((candidateSecondSumWidth n).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _=>[]
def secondSumTail (n : Nat) : List ComputeStmt := (candidateSecondSumWidth n).surfaceBody.drop 3

theorem secondSum_split (n : Nat) : (candidateSecondSumWidth n).surfaceBody=
    secondSumHead n ++ [.forRangeDyn "r10_lane" (.constNat 0) (.constNat 127) (.constNat 1) (secondSumLoop n)] ++
      secondSumTail n := rfl

def secondSumExpected {α : Type} (n : Nat) (fits : n≤127) (flags : Lane→Bool) (cur : Nat) :
    Values α .int [n] := fun j=>Int.ofNat (positionPrefix flags 2 cur)

structure SecondSumReady {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (flags : Lane→Bool)
    (cur : Nat) (s : State α) : Prop where
  z : s.regs .nat [n] "r10_z"=some (fun j=>j.1.val)
  value : s.regs .int [n] "r10_value"=some (secondSumExpected n fits flags cur)
  input : ∀ i : Lane, (s.mem "candidate_vwhere_1" i.val).read .int=Int.ofNat (selectPosition flags i 2)

def secondSumSetup {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (secondSumHead n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [secondSumHead,candidateSecondSumWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl

theorem secondSum_setup_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) : Safety.traceSafeList M b (secondSumHead n) s := by
  simp [secondSumHead,candidateSecondSumWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]

theorem secondSum_setup_ready {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (source : ∀ i : Lane, (s.mem "candidate_vwhere_1" i.val).read .int=Int.ofNat (selectPosition flags i 2)) :
    SecondSumReady n fits flags 0 (secondSumSetup n M s).val := by
  constructor
  · simp [secondSumSetup,State.setReg]
  · simp [secondSumSetup,State.setReg]
    funext j
    simp [secondSumExpected,scanPrefix,positionPrefix]
  · exact source

def secondSumStep {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (h : SecondSumReady n fits flags cur s) :
    {t : State α // run M (secondSumLoop n) (s.setReg "r10_lane" .nat [] (fun _=>cur))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [secondSumLoop,candidateSecondSumWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  rfl

theorem secondSum_step_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (inside : cur<127) (h : SecondSumReady n fits flags cur s)
    (b : RegionName→Nat) (input : 127≤b "candidate_vwhere_1") :
    Safety.traceSafeList M b (secondSumLoop n) (s.setReg "r10_lane" .nat [] (fun _=>cur)) := by
  simp [secondSumLoop,candidateSecondSumWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  exact inside.trans_le input

theorem secondSum_step_ready {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (inside : cur<127) (h : SecondSumReady n fits flags cur s) :
    SecondSumReady n fits flags (cur+1) (secondSumStep n fits M s flags cur h).val := by
  constructor
  · simp [secondSumStep,State.setReg,h.z]
  · simp [secondSumStep,State.setReg,secondSumExpected]
    funext j
    have input := h.input (laneMod cur)
    have offset : (laneMod cur).val=cur := Nat.mod_eq_of_lt inside
    rw [offset] at input
    simp only [bop,integralMod,Broadcast.leftIndex,Broadcast.rightIndex,input,secondSumExpected,positionPrefix_succ,Int.ofNat_eq_natCast,Int.natCast_add]
  · exact h.input

def secondSumStore {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : SecondSumReady n fits flags 127 s) :
    {t : State α // run M (secondSumTail n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [secondSumTail,candidateSecondSumWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  rfl

theorem secondSum_store_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : SecondSumReady n fits flags 127 s) (b : RegionName→Nat) (out : n≤b "candidate_vsum_2") :
    Safety.traceSafeList M b (secondSumTail n) s := by
  simp [secondSumTail,candidateSecondSumWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  intro j
  exact j.isLt.trans_le out

theorem secondSum_store_cell {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : SecondSumReady n fits flags 127 s) (j : Fin n) :
    (secondSumStore n fits M s flags h).val.mem "candidate_vsum_2" j.val=
      Cell.mk .int (Int.ofNat (positionPrefix flags 2 127)) := by
  simp only [secondSumStore]
  exact dense_at n "candidate_vsum_2" _ _ j.val j.isLt

theorem secondSum_store_frame {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : SecondSumReady n fits flags 127 s) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vsum_2") (n ≤ i)) :
    (secondSumStore n fits M s flags h).val.mem r i=s.mem r i := by
  simp only [secondSumStore]
  exact dense_frame n "candidate_vsum_2" _ _ r i outside

#axiomsClean secondSum_step_ready
#axiomsClean secondSum_step_safe
#axiomsClean secondSum_store_cell

end
end VeriTile.Triton.FP.MTPBoundary
