import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton FP.DenseRoundtrip FP.PointwiseScratch
open VeriTile.Triton.FP.Structural
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


def candidateChooseFirstCountRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateChooseFirstCountWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateChooseFirstCountWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateChooseFirstCount_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_veq_1") (h0 : n≤b "candidate_vcumsum") :
    Safety.traceSafeList M b (candidateChooseFirstCountWidth n).surfaceBody s := by
  simp [candidateChooseFirstCountWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact j.isLt.trans_le h0)

theorem candidateChooseFirstCount_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateChooseFirstCountRun n M s).val.mem "candidate_veq_1" j.val=Cell.mk .bool (decide ((s.mem "candidate_vcumsum" j.val).read .int = 1)) := by
  simp only [candidateChooseFirstCountRun]
  rw [dense_at n "candidate_veq_1" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateChooseFirstCount_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_veq_1" ∨ n ≤ i) :
    (candidateChooseFirstCountRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateChooseFirstCountRun]
  exact dense_frame n "candidate_veq_1" _ _ r i outside

#axiomsClean candidateChooseFirstCount_safe
#axiomsClean candidateChooseFirstCount_cell

def candidateFirstFlagRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateFirstFlagWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateFirstFlagWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateFirstFlag_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_vbitwise_and") (h0 : n≤b "candidate_veq") (h1 : n≤b "candidate_veq_1") :
    Safety.traceSafeList M b (candidateFirstFlagWidth n).surfaceBody s := by
  simp [candidateFirstFlagWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact j.isLt.trans_le h0)
    | (intro j; exact j.isLt.trans_le h1)

theorem candidateFirstFlag_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateFirstFlagRun n M s).val.mem "candidate_vbitwise_and" j.val=Cell.mk .bool ((s.mem "candidate_veq" j.val).read .bool && (s.mem "candidate_veq_1" j.val).read .bool) := by
  simp only [candidateFirstFlagRun]
  rw [dense_at n "candidate_vbitwise_and" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateFirstFlag_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vbitwise_and" ∨ n ≤ i) :
    (candidateFirstFlagRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateFirstFlagRun]
  exact dense_frame n "candidate_vbitwise_and" _ _ r i outside

#axiomsClean candidateFirstFlag_safe
#axiomsClean candidateFirstFlag_cell

def candidateFirstPositionRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateFirstPositionWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateFirstPositionWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateFirstPosition_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_vwhere") (h0 : n≤b "candidate_vbitwise_and") :
    Safety.traceSafeList M b (candidateFirstPositionWidth n).surfaceBody s := by
  simp [candidateFirstPositionWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact j.isLt.trans_le h0)

theorem candidateFirstPosition_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateFirstPositionRun n M s).val.mem "candidate_vwhere" j.val=Cell.mk .int (if (s.mem "candidate_vbitwise_and" j.val).read .bool then 1+Int.ofNat j.val else 0) := by
  simp only [candidateFirstPositionRun]
  rw [dense_at n "candidate_vwhere" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateFirstPosition_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vwhere" ∨ n ≤ i) :
    (candidateFirstPositionRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateFirstPositionRun]
  exact dense_frame n "candidate_vwhere" _ _ r i outside

#axiomsClean candidateFirstPosition_safe
#axiomsClean candidateFirstPosition_cell

def candidateChooseSecondCountRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateChooseSecondCountWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateChooseSecondCountWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateChooseSecondCount_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_veq_2") (h0 : n≤b "candidate_vcumsum") :
    Safety.traceSafeList M b (candidateChooseSecondCountWidth n).surfaceBody s := by
  simp [candidateChooseSecondCountWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact j.isLt.trans_le h0)

theorem candidateChooseSecondCount_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateChooseSecondCountRun n M s).val.mem "candidate_veq_2" j.val=Cell.mk .bool (decide ((s.mem "candidate_vcumsum" j.val).read .int = 2)) := by
  simp only [candidateChooseSecondCountRun]
  rw [dense_at n "candidate_veq_2" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateChooseSecondCount_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_veq_2" ∨ n ≤ i) :
    (candidateChooseSecondCountRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateChooseSecondCountRun]
  exact dense_frame n "candidate_veq_2" _ _ r i outside

#axiomsClean candidateChooseSecondCount_safe
#axiomsClean candidateChooseSecondCount_cell

def candidateSecondFlagRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateSecondFlagWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateSecondFlagWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateSecondFlag_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_vbitwise_and_1") (h0 : n≤b "candidate_veq") (h1 : n≤b "candidate_veq_2") :
    Safety.traceSafeList M b (candidateSecondFlagWidth n).surfaceBody s := by
  simp [candidateSecondFlagWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact j.isLt.trans_le h0)
    | (intro j; exact j.isLt.trans_le h1)

theorem candidateSecondFlag_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateSecondFlagRun n M s).val.mem "candidate_vbitwise_and_1" j.val=Cell.mk .bool ((s.mem "candidate_veq" j.val).read .bool && (s.mem "candidate_veq_2" j.val).read .bool) := by
  simp only [candidateSecondFlagRun]
  rw [dense_at n "candidate_vbitwise_and_1" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateSecondFlag_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vbitwise_and_1" ∨ n ≤ i) :
    (candidateSecondFlagRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateSecondFlagRun]
  exact dense_frame n "candidate_vbitwise_and_1" _ _ r i outside

#axiomsClean candidateSecondFlag_safe
#axiomsClean candidateSecondFlag_cell

def candidateSecondPositionRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateSecondPositionWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateSecondPositionWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateSecondPosition_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_vwhere_1") (h0 : n≤b "candidate_vbitwise_and_1") :
    Safety.traceSafeList M b (candidateSecondPositionWidth n).surfaceBody s := by
  simp [candidateSecondPositionWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact j.isLt.trans_le h0)

theorem candidateSecondPosition_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateSecondPositionRun n M s).val.mem "candidate_vwhere_1" j.val=Cell.mk .int (if (s.mem "candidate_vbitwise_and_1" j.val).read .bool then 1+Int.ofNat j.val else 0) := by
  simp only [candidateSecondPositionRun]
  rw [dense_at n "candidate_vwhere_1" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateSecondPosition_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vwhere_1" ∨ n ≤ i) :
    (candidateSecondPositionRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateSecondPositionRun]
  exact dense_frame n "candidate_vwhere_1" _ _ r i outside

#axiomsClean candidateSecondPosition_safe
#axiomsClean candidateSecondPosition_cell

end
end VeriTile.Triton.FP.MTPBoundary
