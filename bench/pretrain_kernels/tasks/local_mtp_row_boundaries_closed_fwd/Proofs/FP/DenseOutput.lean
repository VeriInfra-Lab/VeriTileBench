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


def candidateStackRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateStackWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStackWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateStack_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_vstack") (h0 : 1≤b "candidate_vsum_1") (h1 : 1≤b "candidate_vsum_2") :
    Safety.traceSafeList M b (candidateStackWidth n).surfaceBody s := by
  simp [candidateStackWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | exact h0
    | exact h1

theorem candidateStack_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateStackRun n M s).val.mem "candidate_vstack" j.val=Cell.mk .int (if j.val<1 then (s.mem "candidate_vsum_1" 0).read .int else (s.mem "candidate_vsum_2" 0).read .int) := by
  simp only [candidateStackRun]
  rw [dense_at n "candidate_vstack" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateStack_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vstack" ∨ n ≤ i) :
    (candidateStackRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateStackRun]
  exact dense_frame n "candidate_vstack" _ _ r i outside

#axiomsClean candidateStack_safe
#axiomsClean candidateStack_cell

def originalClosedOutputIntsRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (originalClosedOutputIntsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalClosedOutputIntsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem originalClosedOutputInts_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "vcat") (h0 : 127≤b "vsort_value") :
    Safety.traceSafeList M b (originalClosedOutputIntsWidth n).surfaceBody s := by
  simp [originalClosedOutputIntsWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact (Nat.mod_lt _ (by decide : 0<127)).trans_le h0)

theorem originalClosedOutputInts_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (originalClosedOutputIntsRun n M s).val.mem "vcat" j.val=Cell.mk .int (if j.val<1 then 0 else if j.val<3 then (s.mem "vsort_value" ((j.val-1)%127)).read .int else 128) := by
  simp only [originalClosedOutputIntsRun]
  rw [dense_at n "vcat" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem originalClosedOutputInts_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "vcat" ∨ n ≤ i) :
    (originalClosedOutputIntsRun n M s).val.mem r i=s.mem r i := by
  simp only [originalClosedOutputIntsRun]
  exact dense_frame n "vcat" _ _ r i outside

#axiomsClean originalClosedOutputInts_safe
#axiomsClean originalClosedOutputInts_cell

def originalOpenOutputIntsRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (originalOpenOutputIntsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalOpenOutputIntsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem originalOpenOutputInts_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "vcat") (h0 : 127≤b "vsort_value") (h1 : 2≤b "constant32f19ce4c2") :
    Safety.traceSafeList M b (originalOpenOutputIntsWidth n).surfaceBody s := by
  simp [originalOpenOutputIntsWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact (Nat.mod_lt _ (by decide : 0<127)).trans_le h0)
    | (intro j; exact (Nat.mod_lt _ (by decide : 0<2)).trans_le h1)

theorem originalOpenOutputInts_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (originalOpenOutputIntsRun n M s).val.mem "vcat" j.val=Cell.mk .int (if j.val<1 then 0 else if j.val<3 then (s.mem "vsort_value" ((j.val-1)%127)).read .int else (s.mem "constant32f19ce4c2" ((j.val-3)%2)).read .int) := by
  simp only [originalOpenOutputIntsRun]
  rw [dense_at n "vcat" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem originalOpenOutputInts_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "vcat" ∨ n ≤ i) :
    (originalOpenOutputIntsRun n M s).val.mem r i=s.mem r i := by
  simp only [originalOpenOutputIntsRun]
  exact dense_frame n "vcat" _ _ r i outside

#axiomsClean originalOpenOutputInts_safe
#axiomsClean originalOpenOutputInts_cell

def candidateClosedOutputIntsRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateClosedOutputIntsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateClosedOutputIntsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateClosedOutputInts_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_vcat") (h0 : 2≤b "candidate_vstack") :
    Safety.traceSafeList M b (candidateClosedOutputIntsWidth n).surfaceBody s := by
  simp [candidateClosedOutputIntsWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact (Nat.mod_lt _ (by decide : 0<2)).trans_le h0)

theorem candidateClosedOutputInts_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateClosedOutputIntsRun n M s).val.mem "candidate_vcat" j.val=Cell.mk .int (if j.val<1 then 0 else if j.val<3 then (s.mem "candidate_vstack" ((j.val-1)%2)).read .int else 128) := by
  simp only [candidateClosedOutputIntsRun]
  rw [dense_at n "candidate_vcat" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateClosedOutputInts_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vcat" ∨ n ≤ i) :
    (candidateClosedOutputIntsRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateClosedOutputIntsRun]
  exact dense_frame n "candidate_vcat" _ _ r i outside

#axiomsClean candidateClosedOutputInts_safe
#axiomsClean candidateClosedOutputInts_cell

def candidateOpenOutputIntsRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateOpenOutputIntsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateOpenOutputIntsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateOpenOutputInts_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_vcat") (h0 : 2≤b "candidate_vstack") (h1 : 2≤b "constant32f19ce4c2") :
    Safety.traceSafeList M b (candidateOpenOutputIntsWidth n).surfaceBody s := by
  simp [candidateOpenOutputIntsWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact (Nat.mod_lt _ (by decide : 0<2)).trans_le h0)
    | (intro j; exact (Nat.mod_lt _ (by decide : 0<2)).trans_le h1)

theorem candidateOpenOutputInts_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateOpenOutputIntsRun n M s).val.mem "candidate_vcat" j.val=Cell.mk .int (if j.val<1 then 0 else if j.val<3 then (s.mem "candidate_vstack" ((j.val-1)%2)).read .int else (s.mem "constant32f19ce4c2" ((j.val-3)%2)).read .int) := by
  simp only [candidateOpenOutputIntsRun]
  rw [dense_at n "candidate_vcat" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateOpenOutputInts_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vcat" ∨ n ≤ i) :
    (candidateOpenOutputIntsRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateOpenOutputIntsRun]
  exact dense_frame n "candidate_vcat" _ _ r i outside

#axiomsClean candidateOpenOutputInts_safe
#axiomsClean candidateOpenOutputInts_cell

end
end VeriTile.Triton.FP.MTPBoundary
