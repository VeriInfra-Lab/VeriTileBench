import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCore
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientWords
import bench.support.FP.PointwiseScratch
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices

def gradientWidth (probRegion gradRegion outRegion : RegionName) (n : Nat) : ComputeKernel :=
  triton {
    r9_z = tl.arange($(n))
    r9_lane = tl.arange($(128))
    r9_row_values = tl.load($(probRegion) + ((((r9_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r9_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r9_z[:, None] / $(128)) % $(128)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_row_grad = tl.load($(gradRegion) + ((((r9_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r9_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r9_z[:, None] / $(128)) % $(128)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_weighted = r9_row_grad * r9_row_values
    r9_dot_grad = tl.sum(r9_weighted, axis=1)
    r9_value = (tl.load($(gradRegion) + ((((r9_z / $(65536)) % $(2)) * $(65536)) + (((r9_z / $(16384)) % $(4)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32) - r9_dot_grad) * tl.load($(probRegion) + ((((r9_z / $(65536)) % $(2)) * $(65536)) + (((r9_z / $(16384)) % $(4)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(outRegion) + r9_z, r9_value)
  }

theorem original_gradient_code : gradientOriginal9.surfaceBody =
    (gradientWidth "vsoftmax" "vto_copy_2" "vsoftmax_backward_data" 131072).surfaceBody := rfl

theorem candidate_gradient_code : gradientCandidate9.surfaceBody =
    (gradientWidth "candidate_vsoftmax" "candidate_vto_copy_3" "candidate_vsoftmax_backward_data" 131072).surfaceBody := rfl

def gradientAddress (z lane : Nat) : Nat :=
  ((z/65536)%2)*65536 + ((z/16384)%4)*16384 + ((z/128)%128)*128 + lane%128

theorem gradient_input_bound (z lane : Nat) :
    gradientAddress z lane<131072 := by
  unfold gradientAddress
  omega

def gradientRows (n : Nat) (s : State Carrier) (r : RegionName) : Values Carrier .real [n,128] :=
  fun i=>(s.mem r (gradientAddress i.1.val i.2.1.val)).read .real

def gradientRaw (probRegion gradRegion : RegionName) (n : Nat) (M : Algebra Carrier) (s : State Carrier) (j : Fin n) : Carrier :=
  let p := gradientRows n s probRegion
  let g := gradientRows n s gradRegion
  let w : Values Carrier .real [n,128] :=
    fun i=>M.binary (some .fp32) .real .mul (g i) (p i)
  let dot := M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w
  let gOwn := (s.mem gradRegion (gradientAddress j.val j.val)).read .real
  let pOwn := (s.mem probRegion (gradientAddress j.val j.val)).read .real
  M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
    (M.binary (some .fp32) .real .sub gOwn (dot (j,PUnit.unit))) pOwn)

def gradientRun (probRegion gradRegion outRegion : RegionName) (n : Nat) (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M (gradientWidth probRegion gradRegion outRegion n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [gradientWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim]
  rfl

theorem gradient_safe (probRegion gradRegion outRegion : RegionName) (n : Nat) (M : Algebra Carrier) (s : State Carrier)
    (b : RegionName→Nat) (prob : 131072≤b probRegion) (grad : 131072≤b gradRegion) (output : n≤b outRegion) :
    Safety.traceSafeList M b (gradientWidth probRegion gradRegion outRegion n).surfaceBody s := by
  simp [gradientWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim]
  repeat' apply And.intro
  · intro i j
    exact (gradient_input_bound i.val j.val).trans_le prob
  · intro i j
    exact (gradient_input_bound i.val j.val).trans_le grad
  · intro i
    exact (gradient_input_bound i.val i.val).trans_le grad
  · intro i
    exact (gradient_input_bound i.val i.val).trans_le prob
  · intro i
    exact i.isLt.trans_le output

theorem gradient_cell (probRegion gradRegion outRegion : RegionName) (n : Nat) (M : Algebra Carrier) (loads : M.fp32Load=id)
    (s : State Carrier) (j : Fin n) :
    (gradientRun probRegion gradRegion outRegion n M s).val.mem outRegion j.val=Cell.mk .real (gradientRaw probRegion gradRegion n M s j) := by
  simp only [gradientRun]
  rw [dense_at n outRegion _ _ j.val j.isLt]
  simp [gradientRaw,gradientRows,gradientAddress,loads,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv]
  all_goals rfl

theorem gradient_frame (probRegion gradRegion outRegion : RegionName) (n : Nat) (M : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ outRegion) (n ≤ i)) :
    (gradientRun probRegion gradRegion outRegion n M s).val.mem r i=s.mem r i := by
  simp only [gradientRun]
  exact dense_frame n outRegion _ _ r i outside

#axiomsClean gradient_safe
#axiomsClean gradient_cell
end
end VeriTile.Triton.FP.TEMlaPair.Forward
