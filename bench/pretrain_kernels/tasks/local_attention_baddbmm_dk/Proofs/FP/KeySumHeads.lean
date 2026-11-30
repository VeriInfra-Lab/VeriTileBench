import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.ValueSumHeads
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

def keyHeadsAddress (i j : Nat) : Nat :=
  ((i / 131072) % 2) * 262144 + ((i / 16384) % 8) * 32768 +
    j * 16384 + (i % 128) * 128 + (i / 128) % 128

theorem keyHeadsAddress_bound (i : Nat) (j : Fin 2) :
    keyHeadsAddress i j.val < 524288 := by
  unfold keyHeadsAddress
  have bound := j.isLt
  omega

def keyHeadsLoad (region : RegionName) (n : Nat) (s : State Carrier) :
    Values Carrier .bf16 [n,2] :=
  fun i=>(s.mem region (keyHeadsAddress i.1.val i.2.1.val)).read .bf16

def keyHeadsResult (region : RegionName) (n : Nat) (s : State Carrier) (j : Fin n) :=
  sumBF (shape:=[n,2]) 1 Bool.false (keyHeadsLoad region n s) (j,PUnit.unit)

theorem keyHeadsOrigin (region : RegionName) (n : Nat) (positive : 0<n) (s : State Carrier)
    (a b : FP.Value .bf16)
    (first : (s.mem region 0).read .bf16=value16 a)
    (second : (s.mem region 16384).read .bf16=value16 b) :
    keyHeadsResult region n s ⟨0,positive⟩=value16
      (FP.add .ieeeValue (FP.add .ieeeValue zero16 a) b) := by
  unfold keyHeadsResult sumBF
  have entries : List.finRange (TileShape.axisDim [n,2] 1) = [(0 : Fin 2),(1 : Fin 2)] := by
    change List.finRange 2 = [(0 : Fin 2),1]
    decide +kernel
  rw [entries]
  simp only [List.foldl_cons,List.foldl_nil]
  have a0 : keyHeadsLoad region n s (reductionIndex 1 Bool.false (⟨0,positive⟩,PUnit.unit) (0 : Fin 2)) =
      value16 a := by
    change (s.mem region (keyHeadsAddress 0 0)).read .bf16=_
    simpa [keyHeadsAddress] using first
  have a1 : keyHeadsLoad region n s (reductionIndex 1 Bool.false (⟨0,positive⟩,PUnit.unit) (1 : Fin 2)) =
      value16 b := by
    change (s.mem region (keyHeadsAddress 0 1)).read .bf16=_
    simpa [keyHeadsAddress] using second
  change value16 (FP.add .ieeeValue
    (FP.add .ieeeValue zero16 (keyHeadsLoad region n s
      (reductionIndex 1 Bool.false (⟨0,positive⟩,PUnit.unit) (0 : Fin 2))).1)
    (keyHeadsLoad region n s
      (reductionIndex 1 Bool.false (⟨0,positive⟩,PUnit.unit) (1 : Fin 2))).1) = _
  rw [a0,a1]
  rfl


def oldKeySumHeadsRun (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile Bool.false (valueRest rest)) (oldKeySumHeadsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldKeySumHeadsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim,value_sum]
  rfl

theorem oldKeySumHeads_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (bounds : RegionName→Nat) (input : 524288≤bounds "vbmm_3") (output : n≤bounds "vsum_1") :
    Safety.traceSafeList (profile Bool.false (valueRest rest)) bounds (oldKeySumHeadsWidth n).surfaceBody s := by
  simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,oldKeySumHeadsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim,value_sum]
  constructor
  · intro i
    constructor
    · simpa only [keyHeadsAddress,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using
        (keyHeadsAddress_bound i.val 0).trans_le input
    · simpa only [keyHeadsAddress,show ((1 : Fin 2).val)=1 by decide,Nat.one_mul] using
        (keyHeadsAddress_bound i.val 1).trans_le input
  · intro i
    exact i.isLt.trans_le output

theorem oldKeySumHeads_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (oldKeySumHeadsRun n rest s).val.mem "vsum_1" j.val=Cell.mk .bf16 (keyHeadsResult "vbmm_3" n s j) := by
  simp only [oldKeySumHeadsRun]
  rw [dense_at n "vsum_1" _ _ j.val j.isLt]
  simp [keyHeadsResult,keyHeadsLoad,keyHeadsAddress,bop,Broadcast.leftIndex,Broadcast.rightIndex,
    ofFloat,toFloat,TileShape.dropInsertedIndex,integralMod,integralFloorDiv]
  all_goals rfl

#axiomsClean oldKeySumHeads_safe
#axiomsClean oldKeySumHeads_cell

def newKeySumHeadsRun (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile Bool.false (valueRest rest)) (newKeySumHeadsWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newKeySumHeadsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim,value_sum]
  rfl

theorem newKeySumHeads_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (bounds : RegionName→Nat) (input : 524288≤bounds "candidate_vmul") (output : n≤bounds "candidate_vsum_1") :
    Safety.traceSafeList (profile Bool.false (valueRest rest)) bounds (newKeySumHeadsWidth n).surfaceBody s := by
  simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,newKeySumHeadsWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim,value_sum]
  constructor
  · intro i
    constructor
    · simpa only [keyHeadsAddress,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using
        (keyHeadsAddress_bound i.val 0).trans_le input
    · simpa only [keyHeadsAddress,show ((1 : Fin 2).val)=1 by decide,Nat.one_mul] using
        (keyHeadsAddress_bound i.val 1).trans_le input
  · intro i
    exact i.isLt.trans_le output

theorem newKeySumHeads_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (newKeySumHeadsRun n rest s).val.mem "candidate_vsum_1" j.val=Cell.mk .bf16 (keyHeadsResult "candidate_vmul" n s j) := by
  simp only [newKeySumHeadsRun]
  rw [dense_at n "candidate_vsum_1" _ _ j.val j.isLt]
  simp [keyHeadsResult,keyHeadsLoad,keyHeadsAddress,bop,Broadcast.leftIndex,Broadcast.rightIndex,
    ofFloat,toFloat,TileShape.dropInsertedIndex,integralMod,integralFloorDiv]
  all_goals rfl

#axiomsClean newKeySumHeads_safe
#axiomsClean newKeySumHeads_cell

end
end VeriTile.Triton.FP.BaddbmmMask
