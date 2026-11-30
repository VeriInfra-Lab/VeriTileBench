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


def originalOpenCast64Run {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (originalOpenCast64Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalOpenCast64Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem originalOpenCast64_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (input : n≤b "vcat") (dst : n≤b "vto_copy") :
    Safety.traceSafeList M b (originalOpenCast64Width n).surfaceBody s := by
  simp [originalOpenCast64Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  constructor
  · intro j
    exact j.isLt.trans_le input
  · intro j
    exact j.isLt.trans_le dst

theorem originalOpenCast64_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (originalOpenCast64Run n M s).val.mem "vto_copy" j.val=Cell.mk .real (M.cast (some .fp64) .real .real (M.fromInt none ((s.mem "vcat" j.val).read .int))) := by
  simp only [originalOpenCast64Run]
  rw [dense_at n "vto_copy" _ _ j.val j.isLt] <;> rfl

theorem originalOpenCast64_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "vto_copy") (n ≤ i)) :
    (originalOpenCast64Run n M s).val.mem r i=s.mem r i := by
  simp only [originalOpenCast64Run]
  exact dense_frame n "vto_copy" _ _ r i outside

#axiomsClean originalOpenCast64_safe
#axiomsClean originalOpenCast64_cell

def originalOpenCastBF16Run {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (originalOpenCastBF16Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalOpenCastBF16Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem originalOpenCastBF16_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (input : n≤b "vto_copy") (dst : n≤b "vto_copy_1") :
    Safety.traceSafeList M b (originalOpenCastBF16Width n).surfaceBody s := by
  simp [originalOpenCastBF16Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  constructor
  · intro j
    exact j.isLt.trans_le input
  · intro j
    exact j.isLt.trans_le dst

theorem originalOpenCastBF16_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (originalOpenCastBF16Run n M s).val.mem "vto_copy_1" j.val=Cell.mk .bf16 (M.cast none .real .bf16 ((s.mem "vto_copy" j.val).read .real)) := by
  simp only [originalOpenCastBF16Run]
  rw [dense_at n "vto_copy_1" _ _ j.val j.isLt] <;> rfl

theorem originalOpenCastBF16_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "vto_copy_1") (n ≤ i)) :
    (originalOpenCastBF16Run n M s).val.mem r i=s.mem r i := by
  simp only [originalOpenCastBF16Run]
  exact dense_frame n "vto_copy_1" _ _ r i outside

#axiomsClean originalOpenCastBF16_safe
#axiomsClean originalOpenCastBF16_cell

def originalOpenReturnRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (originalOpenReturnWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalOpenReturnWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem originalOpenReturn_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (input : n≤b "vto_copy_1") (dst : n≤b "out") :
    Safety.traceSafeList M b (originalOpenReturnWidth n).surfaceBody s := by
  simp [originalOpenReturnWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  constructor
  · intro j
    exact j.isLt.trans_le input
  · intro j
    exact j.isLt.trans_le dst

theorem originalOpenReturn_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (originalOpenReturnRun n M s).val.mem "out" j.val=Cell.mk .bf16 ((s.mem "vto_copy_1" j.val).read .bf16) := by
  simp only [originalOpenReturnRun]
  rw [dense_at n "out" _ _ j.val j.isLt] <;> rfl

theorem originalOpenReturn_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "out") (n ≤ i)) :
    (originalOpenReturnRun n M s).val.mem r i=s.mem r i := by
  simp only [originalOpenReturnRun]
  exact dense_frame n "out" _ _ r i outside

#axiomsClean originalOpenReturn_safe
#axiomsClean originalOpenReturn_cell

def candidateOpenCastBF16Run {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateOpenCastBF16Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateOpenCastBF16Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateOpenCastBF16_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (input : n≤b "candidate_vcat") (dst : n≤b "candidate_vto_copy_1") :
    Safety.traceSafeList M b (candidateOpenCastBF16Width n).surfaceBody s := by
  simp [candidateOpenCastBF16Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  constructor
  · intro j
    exact j.isLt.trans_le input
  · intro j
    exact j.isLt.trans_le dst

theorem candidateOpenCastBF16_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateOpenCastBF16Run n M s).val.mem "candidate_vto_copy_1" j.val=Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none ((s.mem "candidate_vcat" j.val).read .int))) := by
  simp only [candidateOpenCastBF16Run]
  rw [dense_at n "candidate_vto_copy_1" _ _ j.val j.isLt] <;> rfl

theorem candidateOpenCastBF16_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vto_copy_1") (n ≤ i)) :
    (candidateOpenCastBF16Run n M s).val.mem r i=s.mem r i := by
  simp only [candidateOpenCastBF16Run]
  exact dense_frame n "candidate_vto_copy_1" _ _ r i outside

#axiomsClean candidateOpenCastBF16_safe
#axiomsClean candidateOpenCastBF16_cell

def candidateOpenReturnRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateOpenReturnWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateOpenReturnWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateOpenReturn_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (input : n≤b "candidate_vto_copy_1") (dst : n≤b "out") :
    Safety.traceSafeList M b (candidateOpenReturnWidth n).surfaceBody s := by
  simp [candidateOpenReturnWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  constructor
  · intro j
    exact j.isLt.trans_le input
  · intro j
    exact j.isLt.trans_le dst

theorem candidateOpenReturn_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateOpenReturnRun n M s).val.mem "out" j.val=Cell.mk .bf16 ((s.mem "candidate_vto_copy_1" j.val).read .bf16) := by
  simp only [candidateOpenReturnRun]
  rw [dense_at n "out" _ _ j.val j.isLt] <;> rfl

theorem candidateOpenReturn_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "out") (n ≤ i)) :
    (candidateOpenReturnRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateOpenReturnRun]
  exact dense_frame n "out" _ _ r i outside

#axiomsClean candidateOpenReturn_safe
#axiomsClean candidateOpenReturn_cell

end
end VeriTile.Triton.FP.MTPBoundary
