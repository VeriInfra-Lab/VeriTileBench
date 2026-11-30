import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.KeyNormalizationStep31

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open NormalizationWords

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

private def region (scratch name : String) : RegionName := ⟨scratch ++ name⟩

def code (scratch stem : String) (rows : Nat) : ComputeKernel :=
  let vpow_2_ptr := region scratch "vpow_2"
  let vmean_1_ptr := region scratch "vmean_1"
  muon_register_template [
    "r31_lane" => stem ++ "_lane",
    "r31_value" => stem ++ "_value",
    "r31_z" => stem ++ "_z" ]
  (triton {
    r31_z = tl.arange($(rows))
    r31_lane = tl.arange($(512))
    r31_value = (tl.sum(tl.load($(vpow_2_ptr) + ((((r31_z[:, None] / $(128)) % $(2)) * $(65536)) + ((r31_z[:, None] % $(128)) * $(512)) + r31_lane[None, :]), dtype=tl.float32), axis=1) / 512.0)
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(rows)])
    tl.store($(vmean_1_ptr) + r31_z, r31_value)
  })

def evaluate (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code scratch stem rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 131072≤b (region scratch "vpow_2")) (fit : rows≤256) (out : rows≤b (region scratch "vmean_1")) :
    Safety.traceSafeList (model rest) b (code scratch stem rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frame (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠(region scratch "vmean_1") ∨ rows ≤ i) :
    (evaluate scratch stem rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows (region scratch "vmean_1") _ _ r i outside

theorem words (scratch stem : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 256)
    (divisor : (model rest).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (in0 : MemoryAs s (region scratch "vpow_2") 131072 (fun a => fp square32)) :
    MemoryAs (evaluate scratch stem rest rows s).val (region scratch "vmean_1") rows (fun _ => fp square32) := by
  intro i inside
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vmean_1") _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  rw [divisor]
  let row : Fin rows := ⟨i,inside⟩
  let xs : Values Word .real [rows,512] := fun t =>
    (s.mem (region scratch "vpow_2") (t.1.val/128%2*65536+t.1.val%128*512+t.2.1.val)).read .real
  have values (lane : Fin 512) : xs (row,lane,PUnit.unit)=store32 square32 := by
    have hl := lane.isLt
    change (s.mem (region scratch "vpow_2") (i/128%2*65536+i%128*512+lane.val)).read .real=_
    rw [in0 _ (by omega),read_fp]
  have sum : (model rest).reduceSum (some .fp32) 1 Bool.false xs (row,PUnit.unit)=store32 keySquareSum := by
    change store32 ((List.finRange 512).foldl (fun a l =>
      FP.add .ieeeValue a (xs (row,l,PUnit.unit)).f32) zero32)=_
    simp only [values,store32,VeriTile.Triton.FP.ChunkedLM.fold_constant,List.length_finRange]
    exact congrArg store32 key_square_sum
  change Cell.mk .real ((model rest).cast (some .fp32) .real .real
    ((model rest).binary (some .fp32) .real .div
      ((model rest).reduceSum (some .fp32) 1 Bool.false xs (row,PUnit.unit)) (store32 keyWidth)))=_
  rw [sum]
  change fp (FP.div .ieeeValue keySquareSum keyWidth)=_
  exact congrArg fp key_mean.1

theorem original_source :
    (code "" "r31" 256).surfaceBody =
      ((Kernels.original.surfaceBody.drop 164).take 6) := rfl

theorem candidate_source :
    (code "candidate_" "r29" 256).surfaceBody =
      ((Kernels.candidate.surfaceBody.drop 155).take 6) := rfl

#axiomsClean original_source
#axiomsClean candidate_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.KeyNormalizationStep31
