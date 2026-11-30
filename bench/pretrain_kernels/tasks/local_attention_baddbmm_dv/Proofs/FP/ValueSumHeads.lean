import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.ValueWords
import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Model
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 10500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices

open VeriTile.Triton.FP.BF16AttentionSoftmax (sumBF)

/-- Preserve all other primitives and select an ordered BF16 sum for the grouped-head stage. -/
def valueRest (rest : Algebra Carrier) : Algebra Carrier :=
  {rest with reduceSumTyped := fun p d {shape} ax keep =>
    match d with
    | .bf16 => fun a=>some (sumBF ax keep a)
    | d => rest.reduceSumTyped p d ax keep}

theorem value_sum (rest : Algebra Carrier) (p : Option ComputeDType) {shape : TileShape}
    (ax : Fin shape.length) (keep : Bool) (a : Values Carrier .bf16 shape) :
    (profile Bool.false (valueRest rest)).reduceSumTyped p .bf16 ax keep a =
      some (sumBF ax keep a) := rfl

def sumHeadsAddress (i j : Nat) : Nat :=
  ((i / 131072) % 2) * 262144 + ((i / 16384) % 8) * 32768 +
    j * 16384 + ((i / 128) % 128) * 128 + i % 128

theorem sumHeadsAddress_bound (i : Nat) (j : Fin 2) :
    sumHeadsAddress i j.val < 524288 := by
  unfold sumHeadsAddress
  have bound := j.isLt
  omega

def sumHeadsLoad (region : RegionName) (n : Nat) (s : State Carrier) :
    Values Carrier .bf16 [n,2] :=
  fun i=>(s.mem region (sumHeadsAddress i.1.val i.2.1.val)).read .bf16

def sumHeadsResult (region : RegionName) (n : Nat) (s : State Carrier) (j : Fin n) :=
  sumBF (shape:=[n,2]) 1 Bool.false (sumHeadsLoad region n s) (j,PUnit.unit)

theorem sumHeadsOrigin (region : RegionName) (n : Nat) (positive : 0<n) (s : State Carrier)
    (a b : FP.Value .bf16)
    (first : (s.mem region 0).read .bf16=value16 a)
    (second : (s.mem region 16384).read .bf16=value16 b) :
    sumHeadsResult region n s ⟨0,positive⟩=value16
      (FP.add .ieeeValue (FP.add .ieeeValue zero16 a) b) := by
  unfold sumHeadsResult sumBF
  have entries : List.finRange (TileShape.axisDim [n,2] 1) = [(0 : Fin 2),(1 : Fin 2)] := by
    change List.finRange 2 = [(0 : Fin 2),1]
    decide +kernel
  rw [entries]
  simp only [List.foldl_cons,List.foldl_nil]
  have a0 : sumHeadsLoad region n s (reductionIndex 1 Bool.false (⟨0,positive⟩,PUnit.unit) (0 : Fin 2)) =
      value16 a := by
    change (s.mem region (sumHeadsAddress 0 0)).read .bf16=_
    simpa [sumHeadsAddress] using first
  have a1 : sumHeadsLoad region n s (reductionIndex 1 Bool.false (⟨0,positive⟩,PUnit.unit) (1 : Fin 2)) =
      value16 b := by
    change (s.mem region (sumHeadsAddress 0 1)).read .bf16=_
    simpa [sumHeadsAddress] using second
  change value16 (FP.add .ieeeValue
    (FP.add .ieeeValue zero16 (sumHeadsLoad region n s
      (reductionIndex 1 Bool.false (⟨0,positive⟩,PUnit.unit) (0 : Fin 2))).1)
    (sumHeadsLoad region n s
      (reductionIndex 1 Bool.false (⟨0,positive⟩,PUnit.unit) (1 : Fin 2))).1) = _
  rw [a0,a1]
  rfl


def oldValueSumHeadsRun (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile Bool.false (valueRest rest)) (oldValueSumHeadsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldValueSumHeadsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim,value_sum]
  rfl

theorem oldValueSumHeads_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (bounds : RegionName→Nat) (input : 524288≤bounds "vbmm_2") (output : n≤bounds "vsum_1") :
    Safety.traceSafeList (profile Bool.false (valueRest rest)) bounds (oldValueSumHeadsWidth n).surfaceBody s := by
  simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,oldValueSumHeadsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim,value_sum]
  constructor
  · intro i
    constructor
    · simpa only [sumHeadsAddress,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using
        (sumHeadsAddress_bound i.val 0).trans_le input
    · simpa only [sumHeadsAddress,show ((1 : Fin 2).val)=1 by decide,Nat.one_mul] using
        (sumHeadsAddress_bound i.val 1).trans_le input
  · intro i
    exact i.isLt.trans_le output

theorem oldValueSumHeads_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (oldValueSumHeadsRun n rest s).val.mem "vsum_1" j.val=Cell.mk .bf16 (sumHeadsResult "vbmm_2" n s j) := by
  simp only [oldValueSumHeadsRun]
  rw [dense_at n "vsum_1" _ _ j.val j.isLt]
  simp [sumHeadsResult,sumHeadsLoad,sumHeadsAddress,bop,Broadcast.leftIndex,Broadcast.rightIndex,
    ofFloat,toFloat,TileShape.dropInsertedIndex,integralMod,integralFloorDiv]
  all_goals rfl

#axiomsClean oldValueSumHeads_safe
#axiomsClean oldValueSumHeads_cell

def newValueSumHeadsRun (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile Bool.false (valueRest rest)) (newValueSumHeadsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newValueSumHeadsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim,value_sum]
  rfl

theorem newValueSumHeads_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (bounds : RegionName→Nat) (input : 524288≤bounds "candidate_vbmm_1") (output : n≤bounds "candidate_vsum_1") :
    Safety.traceSafeList (profile Bool.false (valueRest rest)) bounds (newValueSumHeadsWidth n).surfaceBody s := by
  simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,newValueSumHeadsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim,value_sum]
  constructor
  · intro i
    constructor
    · simpa only [sumHeadsAddress,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using
        (sumHeadsAddress_bound i.val 0).trans_le input
    · simpa only [sumHeadsAddress,show ((1 : Fin 2).val)=1 by decide,Nat.one_mul] using
        (sumHeadsAddress_bound i.val 1).trans_le input
  · intro i
    exact i.isLt.trans_le output

theorem newValueSumHeads_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (newValueSumHeadsRun n rest s).val.mem "candidate_vsum_1" j.val=Cell.mk .bf16 (sumHeadsResult "candidate_vbmm_1" n s j) := by
  simp only [newValueSumHeadsRun]
  rw [dense_at n "candidate_vsum_1" _ _ j.val j.isLt]
  simp [sumHeadsResult,sumHeadsLoad,sumHeadsAddress,bop,Broadcast.leftIndex,Broadcast.rightIndex,
    ofFloat,toFloat,TileShape.dropInsertedIndex,integralMod,integralFloorDiv]
  all_goals rfl

#axiomsClean newValueSumHeads_safe
#axiomsClean newValueSumHeads_cell

end
end VeriTile.Triton.FP.BaddbmmMask
