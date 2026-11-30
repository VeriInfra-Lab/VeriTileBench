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


def firstSumHead (n : Nat) : List ComputeStmt := (candidateFirstSumWidth n).surfaceBody.take 2
def firstSumLoop (n : Nat) : List ComputeStmt :=
  match ((candidateFirstSumWidth n).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _=>[]
def firstSumTail (n : Nat) : List ComputeStmt := (candidateFirstSumWidth n).surfaceBody.drop 3

theorem firstSum_split (n : Nat) : (candidateFirstSumWidth n).surfaceBody=
    firstSumHead n ++ [.forRangeDyn "r6_lane" (.constNat 0) (.constNat 127) (.constNat 1) (firstSumLoop n)] ++
      firstSumTail n := rfl

def firstSumExpected {α : Type} (n : Nat) (fits : n≤127) (flags : Lane→Bool) (cur : Nat) :
    Values α .int [n] := fun j=>Int.ofNat (positionPrefix flags 1 cur)

structure FirstSumReady {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (flags : Lane→Bool)
    (cur : Nat) (s : State α) : Prop where
  z : s.regs .nat [n] "r6_z"=some (fun j=>j.1.val)
  value : s.regs .int [n] "r6_value"=some (firstSumExpected n fits flags cur)
  input : ∀ i : Lane, (s.mem "candidate_vwhere" i.val).read .int=Int.ofNat (selectPosition flags i 1)

def firstSumSetup {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (firstSumHead n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [firstSumHead,candidateFirstSumWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl

theorem firstSum_setup_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) : Safety.traceSafeList M b (firstSumHead n) s := by
  simp [firstSumHead,candidateFirstSumWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]

theorem firstSum_setup_ready {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (source : ∀ i : Lane, (s.mem "candidate_vwhere" i.val).read .int=Int.ofNat (selectPosition flags i 1)) :
    FirstSumReady n fits flags 0 (firstSumSetup n M s).val := by
  constructor
  · simp [firstSumSetup,State.setReg]
  · simp [firstSumSetup,State.setReg]
    funext j
    simp [firstSumExpected,scanPrefix,positionPrefix]
  · exact source

def firstSumStep {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (h : FirstSumReady n fits flags cur s) :
    {t : State α // run M (firstSumLoop n) (s.setReg "r6_lane" .nat [] (fun _=>cur))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [firstSumLoop,candidateFirstSumWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  rfl

theorem firstSum_step_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (inside : cur<127) (h : FirstSumReady n fits flags cur s)
    (b : RegionName→Nat) (input : 127≤b "candidate_vwhere") :
    Safety.traceSafeList M b (firstSumLoop n) (s.setReg "r6_lane" .nat [] (fun _=>cur)) := by
  simp [firstSumLoop,candidateFirstSumWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  exact inside.trans_le input

theorem firstSum_step_ready {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (cur : Nat) (inside : cur<127) (h : FirstSumReady n fits flags cur s) :
    FirstSumReady n fits flags (cur+1) (firstSumStep n fits M s flags cur h).val := by
  constructor
  · simp [firstSumStep,State.setReg,h.z]
  · simp [firstSumStep,State.setReg,firstSumExpected]
    funext j
    have input := h.input (laneMod cur)
    have offset : (laneMod cur).val=cur := Nat.mod_eq_of_lt inside
    rw [offset] at input
    simp only [bop,integralMod,Broadcast.leftIndex,Broadcast.rightIndex,input,firstSumExpected,positionPrefix_succ,Int.ofNat_eq_natCast,Int.natCast_add]
  · exact h.input

def firstSumStore {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : FirstSumReady n fits flags 127 s) :
    {t : State α // run M (firstSumTail n) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [firstSumTail,candidateFirstSumWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  rfl

theorem firstSum_store_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : FirstSumReady n fits flags 127 s) (b : RegionName→Nat) (out : n≤b "candidate_vsum_1") :
    Safety.traceSafeList M b (firstSumTail n) s := by
  simp [firstSumTail,candidateFirstSumWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,h.z,h.value]
  intro j
  exact j.isLt.trans_le out

theorem firstSum_store_cell {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : FirstSumReady n fits flags 127 s) (j : Fin n) :
    (firstSumStore n fits M s flags h).val.mem "candidate_vsum_1" j.val=
      Cell.mk .int (Int.ofNat (positionPrefix flags 1 127)) := by
  simp only [firstSumStore]
  exact dense_at n "candidate_vsum_1" _ _ j.val j.isLt

theorem firstSum_store_frame {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : FirstSumReady n fits flags 127 s) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vsum_1") (n ≤ i)) :
    (firstSumStore n fits M s flags h).val.mem r i=s.mem r i := by
  simp only [firstSumStore]
  exact dense_frame n "candidate_vsum_1" _ _ r i outside

#axiomsClean firstSum_step_ready
#axiomsClean firstSum_step_safe
#axiomsClean firstSum_store_cell

end
end VeriTile.Triton.FP.MTPBoundary
