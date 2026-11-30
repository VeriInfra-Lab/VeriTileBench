import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SoftmaxRow
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateScorePredicate

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  let candidate_vsub_4_ptr : RegionName := "candidate_vsub_4"
  triton {
    r71_z = tl.arange($(rows))
    r71_value = (tl.cast((r71_z % $(48)), tl.int64) > tl.load($(candidate_vsub_4_ptr) + ((r71_z / $(48)) % $(48)), dtype=tl.int64))
    r71_value = tl.broadcast_to(r71_value, [$(rows)])
    tl.store($(candidate_vgt_ptr) + r71_z, r71_value)
  }

theorem source (shifted : Bool) :
    (code 2304).surfaceBody = ((SourceLayout.candidateBody shifted).drop 365).take 4 := by
  cases shifted <;> rfl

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
    (read0 : 48≤b "candidate_vsub_4") (fit : rows≤2304) (out : rows≤b "candidate_vgt") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vgt" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vgt" _ _ r i outside

def causalMask (i : Nat) : Bool := decide (((i / 48 % 48 : Nat) : Int) < ((i % 48 : Nat) : Int))

theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows≤2304)
    (in0 : MemoryAs s "candidate_vsub_4" 48 (fun a=>signed (a : Int))) :
    MemoryAs (evaluate rest rows s).val "candidate_vgt" rows (fun a=>predicate (causalMask a)) := by
  intro i inside
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vgt" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  have valid : i/48%48<48 := by omega
  simp only [in0 _ valid,read_signed]
  rfl


#axiomsClean source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateScorePredicate
