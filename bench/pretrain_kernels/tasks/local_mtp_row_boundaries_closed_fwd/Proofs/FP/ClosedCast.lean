import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Source
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 16500
set_option maxHeartbeats 6800000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices


def originalClosedCast64Run {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (originalClosedCast64Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalClosedCast64Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem originalClosedCast64_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (input : n≤b "vcat") (dst : n≤b "vto_copy") :
    Safety.traceSafeList M b (originalClosedCast64Width n).surfaceBody s := by
  simp [originalClosedCast64Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  constructor
  · intro j
    exact j.isLt.trans_le input
  · intro j
    exact j.isLt.trans_le dst

theorem originalClosedCast64_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (originalClosedCast64Run n M s).val.mem "vto_copy" j.val=Cell.mk .real (M.cast (some .fp64) .real .real (M.fromInt none ((s.mem "vcat" j.val).read .int))) := by
  simp only [originalClosedCast64Run]
  rw [dense_at n "vto_copy" _ _ j.val j.isLt] <;> rfl

theorem originalClosedCast64_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "vto_copy") (n ≤ i)) :
    (originalClosedCast64Run n M s).val.mem r i=s.mem r i := by
  simp only [originalClosedCast64Run]
  exact dense_frame n "vto_copy" _ _ r i outside

#axiomsClean originalClosedCast64_safe
#axiomsClean originalClosedCast64_cell

def originalClosedCastBF16Run {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (originalClosedCastBF16Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalClosedCastBF16Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem originalClosedCastBF16_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (input : n≤b "vto_copy") (dst : n≤b "vto_copy_1") :
    Safety.traceSafeList M b (originalClosedCastBF16Width n).surfaceBody s := by
  simp [originalClosedCastBF16Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  constructor
  · intro j
    exact j.isLt.trans_le input
  · intro j
    exact j.isLt.trans_le dst

theorem originalClosedCastBF16_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (originalClosedCastBF16Run n M s).val.mem "vto_copy_1" j.val=Cell.mk .bf16 (M.cast none .real .bf16 ((s.mem "vto_copy" j.val).read .real)) := by
  simp only [originalClosedCastBF16Run]
  rw [dense_at n "vto_copy_1" _ _ j.val j.isLt] <;> rfl

theorem originalClosedCastBF16_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "vto_copy_1") (n ≤ i)) :
    (originalClosedCastBF16Run n M s).val.mem r i=s.mem r i := by
  simp only [originalClosedCastBF16Run]
  exact dense_frame n "vto_copy_1" _ _ r i outside

#axiomsClean originalClosedCastBF16_safe
#axiomsClean originalClosedCastBF16_cell

def originalClosedReturnRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (originalClosedReturnWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalClosedReturnWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem originalClosedReturn_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (input : n≤b "vto_copy_1") (dst : n≤b "out") :
    Safety.traceSafeList M b (originalClosedReturnWidth n).surfaceBody s := by
  simp [originalClosedReturnWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  constructor
  · intro j
    exact j.isLt.trans_le input
  · intro j
    exact j.isLt.trans_le dst

theorem originalClosedReturn_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (originalClosedReturnRun n M s).val.mem "out" j.val=Cell.mk .bf16 ((s.mem "vto_copy_1" j.val).read .bf16) := by
  simp only [originalClosedReturnRun]
  rw [dense_at n "out" _ _ j.val j.isLt] <;> rfl

theorem originalClosedReturn_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "out") (n ≤ i)) :
    (originalClosedReturnRun n M s).val.mem r i=s.mem r i := by
  simp only [originalClosedReturnRun]
  exact dense_frame n "out" _ _ r i outside

#axiomsClean originalClosedReturn_safe
#axiomsClean originalClosedReturn_cell

def candidateClosedCastBF16Run {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateClosedCastBF16Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateClosedCastBF16Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateClosedCastBF16_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (input : n≤b "candidate_vcat") (dst : n≤b "candidate_vto_copy_1") :
    Safety.traceSafeList M b (candidateClosedCastBF16Width n).surfaceBody s := by
  simp [candidateClosedCastBF16Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  constructor
  · intro j
    exact j.isLt.trans_le input
  · intro j
    exact j.isLt.trans_le dst

theorem candidateClosedCastBF16_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateClosedCastBF16Run n M s).val.mem "candidate_vto_copy_1" j.val=Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none ((s.mem "candidate_vcat" j.val).read .int))) := by
  simp only [candidateClosedCastBF16Run]
  rw [dense_at n "candidate_vto_copy_1" _ _ j.val j.isLt] <;> rfl

theorem candidateClosedCastBF16_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vto_copy_1") (n ≤ i)) :
    (candidateClosedCastBF16Run n M s).val.mem r i=s.mem r i := by
  simp only [candidateClosedCastBF16Run]
  exact dense_frame n "candidate_vto_copy_1" _ _ r i outside

#axiomsClean candidateClosedCastBF16_safe
#axiomsClean candidateClosedCastBF16_cell

def candidateClosedReturnRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateClosedReturnWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateClosedReturnWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateClosedReturn_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (input : n≤b "candidate_vto_copy_1") (dst : n≤b "out") :
    Safety.traceSafeList M b (candidateClosedReturnWidth n).surfaceBody s := by
  simp [candidateClosedReturnWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  constructor
  · intro j
    exact j.isLt.trans_le input
  · intro j
    exact j.isLt.trans_le dst

theorem candidateClosedReturn_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateClosedReturnRun n M s).val.mem "out" j.val=Cell.mk .bf16 ((s.mem "candidate_vto_copy_1" j.val).read .bf16) := by
  simp only [candidateClosedReturnRun]
  rw [dense_at n "out" _ _ j.val j.isLt] <;> rfl

theorem candidateClosedReturn_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "out") (n ≤ i)) :
    (candidateClosedReturnRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateClosedReturnRun]
  exact dense_frame n "out" _ _ r i outside

#axiomsClean candidateClosedReturn_safe
#axiomsClean candidateClosedReturn_cell

end
end VeriTile.Triton.FP.MTPBoundary
