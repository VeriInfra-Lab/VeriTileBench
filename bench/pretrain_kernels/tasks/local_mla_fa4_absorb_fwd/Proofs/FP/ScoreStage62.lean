import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SoftmaxRow
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreStage62
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity mask16 mask32 nan32 softmaxValue)
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_2_ptr : RegionName := "candidate_vmasked_fill_2"
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  triton {
    r62_z = tl.arange($(rows))
    r62_lane = tl.arange($(128))
    r62_row_values = tl.load($(candidate_vmasked_fill_2_ptr) + ((((r62_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r62_z[:, None] / $(128)) % $(128)) * $(128)) + (r62_lane[None, :] % $(128))), dtype=tl.float32)
    r62_maximum = tl.max(r62_row_values, axis=1, keep_dims=true)
    r62_weights = tl.exp(r62_row_values - r62_maximum)
    r62_total = tl.sum(r62_weights, axis=1)
    r62_maximum = tl.max(r62_row_values, axis=1)
    r62_value = tl.exp(tl.load($(candidate_vmasked_fill_2_ptr) + ((((r62_z / $(16384)) % $(8)) * $(16384)) + (((r62_z / $(128)) % $(128)) * $(128)) + (r62_z % $(128))), dtype=tl.float32) - r62_maximum) / r62_total
    r62_value = r62_value.to(tl.float32)
    r62_value = tl.broadcast_to(r62_value, [$(rows)])
    tl.store($(candidate_vsoftmax_ptr) + r62_z, r62_value)
  }

theorem code_exact : (code 131072).surfaceBody = ((Kernels.candidate.surfaceBody.drop 319).take 11) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 131072≤b "candidate_vmasked_fill_2") (fit : rows≤131072) (out : rows≤b "candidate_vsoftmax") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsoftmax" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vsoftmax" _ _ r i outside

#axiomsClean code_exact
#axiomsClean safe
#axiomsClean frame
theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (input : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun a=>fp (newCausalWord a)))
    (g : Fin 8) (j : Fin 128) (inside : g.val*16384+j.val<rows) :
    (evaluate (witnessRest rest) rows s).val.mem "candidate_vsoftmax" (g.val*16384+j.val)=fp (firstProbability j) := by
  let index := g.val*16384+j.val
  have gb := g.isLt
  have jb := j.isLt
  have group : index/16384%8=g.val := by unfold index; omega
  have q : index/128%128=0 := by unfold index; omega
  have k : index%128=j.val := by unfold index; omega
  change (evaluate (witnessRest rest) rows s).val.mem "candidate_vsoftmax" index=_
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vsoftmax" _ _ index inside]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,canonical_fp32_load ]
  let row : Fin rows := ⟨index,inside⟩
  let src : Values Word .real [rows,128] :=
    fun t => (s.mem "candidate_vmasked_fill_2" (t.1.val/16384%8*16384+t.1.val/128%128*128+t.2.1.val%128)).read .real
  have reads (l : Fin 128) : src (row,l,PUnit.unit)=store32 (wideFirstRow l) := by
    change (s.mem "candidate_vmasked_fill_2" (index/16384%8*16384+index/128%128*128+l.val%128)).read .real=_
    have lb := l.isLt
    rw [group,q,Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt lb,input _ (by omega),read_fp,first_row_logits]
  have same : ∀ (i : Fin 128), (s.mem "candidate_vmasked_fill_2" (g.val*16384+i.val)).read .real=store32 (wideFirstRow i) := by
    intro i
    have ib := i.isLt
    rw [input _ (by omega),read_fp,first_row_logits]
  -- The source matrix's addresses remain in src. Only this observed row is replaced.
  have selected : softmaxValue (elementary (witnessRest rest)) src row
       ((s.mem "candidate_vmasked_fill_2" (g.val*16384+j.val)).read .real)=store32 (firstProbability j) := by
    rw [same j,new_probability rest src row j reads]
  change Cell.mk .real (softmaxValue (elementary (witnessRest rest)) src row
    ((s.mem "candidate_vmasked_fill_2" (index/16384%8*16384+index/128%128*128+index%128)).read .real))=_
  rw [group,q,k,Nat.zero_mul,Nat.add_zero,selected]
  rfl

#axiomsClean words
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreStage62
