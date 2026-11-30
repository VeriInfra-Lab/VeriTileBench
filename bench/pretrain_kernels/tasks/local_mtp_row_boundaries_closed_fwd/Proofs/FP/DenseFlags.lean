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


def originalFlagsRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (originalFlagsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalFlagsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem originalFlags_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "veq") (h0 : n≤b "input0") :
    Safety.traceSafeList M b (originalFlagsWidth n).surfaceBody s := by
  simp [originalFlagsWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact j.isLt.trans_le h0)

theorem originalFlags_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (originalFlagsRun n M s).val.mem "veq" j.val=Cell.mk .bool (decide ((s.mem "input0" j.val).read .int = 2)) := by
  simp only [originalFlagsRun]
  rw [dense_at n "veq" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem originalFlags_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "veq" ∨ n ≤ i) :
    (originalFlagsRun n M s).val.mem r i=s.mem r i := by
  simp only [originalFlagsRun]
  exact dense_frame n "veq" _ _ r i outside

#axiomsClean originalFlags_safe
#axiomsClean originalFlags_cell

def candidateFlagsRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateFlagsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateFlagsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateFlags_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_veq") (h0 : n≤b "input0") :
    Safety.traceSafeList M b (candidateFlagsWidth n).surfaceBody s := by
  simp [candidateFlagsWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact j.isLt.trans_le h0)

theorem candidateFlags_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateFlagsRun n M s).val.mem "candidate_veq" j.val=Cell.mk .bool (decide ((s.mem "input0" j.val).read .int = 2)) := by
  simp only [candidateFlagsRun]
  rw [dense_at n "candidate_veq" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateFlags_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_veq" ∨ n ≤ i) :
    (candidateFlagsRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateFlagsRun]
  exact dense_frame n "candidate_veq" _ _ r i outside

#axiomsClean candidateFlags_safe
#axiomsClean candidateFlags_cell

def originalMarkersRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (originalMarkersWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalMarkersWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem originalMarkers_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "vwhere") (h0 : n≤b "veq") :
    Safety.traceSafeList M b (originalMarkersWidth n).surfaceBody s := by
  simp [originalMarkersWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact j.isLt.trans_le h0)

theorem originalMarkers_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (originalMarkersRun n M s).val.mem "vwhere" j.val=Cell.mk .int (if (s.mem "veq" j.val).read .bool then 1 + Int.ofNat j.val else 129) := by
  simp only [originalMarkersRun]
  rw [dense_at n "vwhere" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem originalMarkers_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "vwhere" ∨ n ≤ i) :
    (originalMarkersRun n M s).val.mem r i=s.mem r i := by
  simp only [originalMarkersRun]
  exact dense_frame n "vwhere" _ _ r i outside

#axiomsClean originalMarkers_safe
#axiomsClean originalMarkers_cell

def candidateBitsRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) :
    {t : State α // run M (candidateBitsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateBitsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl

theorem candidateBits_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (b : RegionName→Nat) (dst : n≤b "candidate_vto_copy") (h0 : n≤b "candidate_veq") :
    Safety.traceSafeList M b (candidateBitsWidth n).surfaceBody s := by
  simp [candidateBitsWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le dst)
    | (intro j; exact j.isLt.trans_le h0)

theorem candidateBits_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α) (j : Fin n) :
    (candidateBitsRun n M s).val.mem "candidate_vto_copy" j.val=Cell.mk .int (if (s.mem "candidate_veq" j.val).read .bool then 1 else 0) := by
  simp only [candidateBitsRun]
  rw [dense_at n "candidate_vto_copy" _ _ j.val j.isLt] <;> simp [numeric,numericEq,numericLt,natLt,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  <;> try rfl

theorem candidateBits_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vto_copy" ∨ n ≤ i) :
    (candidateBitsRun n M s).val.mem r i=s.mem r i := by
  simp only [candidateBitsRun]
  exact dense_frame n "candidate_vto_copy" _ _ r i outside

#axiomsClean candidateBits_safe
#axiomsClean candidateBits_cell

end
end VeriTile.Triton.FP.MTPBoundary
