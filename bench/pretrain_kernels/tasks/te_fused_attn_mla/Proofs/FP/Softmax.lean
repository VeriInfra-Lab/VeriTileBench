import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Source
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Words
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value32 zero32 one32 inf32)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices List.finRange


def softmaxWidth (inputRegion outputRegion : RegionName) (n : Nat) : ComputeKernel :=
  triton {
    r6_z = tl.arange($(n))
    r6_lane = tl.arange($(128))
    r6_row_values = tl.load($(inputRegion) + ((((r6_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r6_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r6_z[:, None] / $(128)) % $(128)) * $(128)) + (r6_lane[None, :] % $(128))), dtype=tl.float32)
    r6_maximum = tl.max(r6_row_values, axis=1, keep_dims=true)
    r6_weights = tl.exp(r6_row_values - r6_maximum)
    r6_total = tl.sum(r6_weights, axis=1)
    r6_maximum = tl.max(r6_row_values, axis=1)
    r6_value = tl.exp(tl.load($(inputRegion) + ((((r6_z / $(65536)) % $(2)) * $(65536)) + (((r6_z / $(16384)) % $(4)) * $(16384)) + (((r6_z / $(128)) % $(128)) * $(128)) + (r6_z % $(128))), dtype=tl.float32) - r6_maximum) / r6_total
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(outputRegion) + r6_z, r6_value)
  }

theorem original6_code : original6.surfaceBody =
    (softmaxWidth "vto_copy" "vsoftmax" 131072).surfaceBody := rfl

theorem candidate6_code : candidate6.surfaceBody =
    (softmaxWidth "candidate_vmasked_fill" "candidate_vsoftmax" 131072).surfaceBody := rfl

def softmaxTileAddress (z lane : Nat) : Nat := ((((z / 65536) % 2) * 65536) + (((z / 16384) % 4) * 16384) + (((z / 128) % 128) * 128) + (lane % 128))
def softmaxQueryAddress (z : Nat) : Nat := ((((z / 65536) % 2) * 65536) + (((z / 16384) % 4) * 16384) + (((z / 128) % 128) * 128) + (z % 128))

theorem softmax_tile_bound (z lane : Nat) : softmaxTileAddress z lane < 131072 := by
  unfold softmaxTileAddress
  omega
theorem softmax_query_bound (z : Nat) : softmaxQueryAddress z < 131072 := by
  unfold softmaxQueryAddress
  omega

def softmaxRows (inputRegion : RegionName) (n : Nat) (s : State Carrier) : Values Carrier .real [n,128] :=
  fun i=>(s.mem inputRegion (softmaxTileAddress i.1.val i.2.1.val)).read .real

def softmaxRaw (inputRegion : RegionName) (n : Nat) (M : Algebra Carrier) (s : State Carrier) (j : Fin n) : Carrier :=
  let rows := softmaxRows inputRegion n s
  let maxKeep := M.reduceMax (some .fp32) (shape:=[n,128]) 1 Bool.true rows
  let weights : Values Carrier .real [n,128] := fun i=>
    M.unary (some .fp32) .exp (M.binary (some .fp32) .real .sub (rows i) (maxKeep (i.1,0,PUnit.unit)))
  let total := M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false weights
  let maxDrop := M.reduceMax (some .fp32) (shape:=[n,128]) 1 Bool.false rows
  let raw := M.unary (some .fp32) .exp (M.binary (some .fp32) .real .sub
    ((s.mem inputRegion (softmaxQueryAddress j.val)).read .real) (maxDrop (j,PUnit.unit)))
  M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .div raw (total (j,PUnit.unit)))

def softmaxRun (inputRegion outputRegion : RegionName) (n : Nat) (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M (softmaxWidth inputRegion outputRegion n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [softmaxWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Option.map,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim]
  try rfl

theorem softmax_safe (inputRegion outputRegion : RegionName) (n : Nat) (M : Algebra Carrier) (s : State Carrier)
    (b : RegionName→Nat) (input : 131072≤b inputRegion) (output : n≤b outputRegion) :
    Safety.traceSafeList M b (softmaxWidth inputRegion outputRegion n).surfaceBody s := by
  simp [softmaxWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Option.map,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim]
  constructor
  · intro i j
    exact (softmax_tile_bound i.val j.val).trans_le input
  · constructor
    · intro i
      exact (softmax_query_bound i.val).trans_le input
    · intro i
      exact i.isLt.trans_le output

theorem softmax_cell (inputRegion outputRegion : RegionName) (n : Nat) (M : Algebra Carrier) (loads : M.fp32Load=id)
    (s : State Carrier) (j : Fin n) :
    (softmaxRun inputRegion outputRegion n M s).val.mem outputRegion j.val=Cell.mk .real (softmaxRaw inputRegion n M s j) := by
  simp only [softmaxRun]
  rw [dense_at n outputRegion _ _ j.val j.isLt]
  simp [softmaxRaw,softmaxRows,softmaxTileAddress,softmaxQueryAddress,loads,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv]
  all_goals rfl

theorem softmax_frame (inputRegion outputRegion : RegionName) (n : Nat) (M : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ outputRegion) (n ≤ i)) :
    (softmaxRun inputRegion outputRegion n M s).val.mem r i=s.mem r i := by
  simp only [softmaxRun]
  exact dense_frame n outputRegion _ _ r i outside

#axiomsClean softmax_safe
#axiomsClean softmax_cell

end
end VeriTile.Triton.FP.TEMlaPair.Forward
