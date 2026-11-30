import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.support.FP.DenseRoundtrip
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.KeyNormMean

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmean_1_ptr : RegionName := "candidate_vmean_1"
  let candidate_vpow_4_ptr : RegionName := "candidate_vpow_4"
  triton {
    r29_z = tl.arange($(rows))
    r29_lane = tl.arange($(512))
    r29_value = (tl.sum(tl.load($(candidate_vpow_4_ptr) + ((r29_z[:, None] * $(512)) + r29_lane[None, :]), dtype=tl.float32), axis=1) / 512.0)
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(rows)])
    tl.store($(candidate_vmean_1_ptr) + r29_z, r29_value)
  }

theorem source (shifted : Bool) :
    (code 128).surfaceBody = ((SourceLayout.candidateBody shifted).drop 155).take 6 := by
  cases shifted <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 65536≤b "candidate_vpow_4") (fit : rows≤128) (out : rows≤b "candidate_vmean_1") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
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

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmean_1" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vmean_1" _ _ r i outside

theorem readback (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 128)
    (divisor : (model rest).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (in0 : MemoryAs s "candidate_vpow_4" 65536 (fun a => fp square32)) :
    MemoryAs (evaluate rest rows s).val "candidate_vmean_1" rows (fun _ => fp square32) := by
  intro i inside
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vmean_1" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  rw [divisor]
  let row : Fin rows := ⟨i,inside⟩
  let xs : Values Word .real [rows,512] := fun t =>
    (s.mem "candidate_vpow_4" (t.1.val * 512 + t.2.1.val)).read .real
  have values (lane : Fin 512) : xs (row,lane,PUnit.unit)=store32 square32 := by
    have hl := lane.isLt
    change (s.mem "candidate_vpow_4" (i * 512 + lane.val)).read .real = _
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

#axiomsClean source
#axiomsClean safe
#axiomsClean frame
#axiomsClean readback

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.KeyNormMean
