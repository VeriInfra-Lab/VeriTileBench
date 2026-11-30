import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionStep13

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

private def region (scratch name : String) : RegionName := ⟨scratch ++ name⟩

open ScoreWitness (scaledGamma addedGamma)

def code (scratch : String) (rows : Nat) : ComputeKernel :=
  let vadd_1_ptr := region scratch "vadd_1"
  let vto_copy_4_ptr := region scratch "vto_copy_4"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = tl.load($(vadd_1_ptr) + r13_z, dtype=tl.float32)
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(vto_copy_4_ptr) + r13_z, r13_value)
  }

def evaluate (scratch : String) (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code scratch rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (scratch : String) (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 512≤b (region scratch "vadd_1")) (fit : rows≤512) (out : rows≤b (region scratch "vto_copy_4")) :
    Safety.traceSafeList (model rest) b (code scratch rows).surfaceBody s := by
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

theorem frame (scratch : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠(region scratch "vto_copy_4") ∨ rows ≤ i) :
    (evaluate scratch rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows (region scratch "vto_copy_4") _ _ r i outside

theorem words (scratch : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 512) (source : MemoryAs s (region scratch "vadd_1") 512 (fun _ => fp addedGamma)) :
    MemoryAs (evaluate scratch rest rows s).val (region scratch "vto_copy_4") rows (fun _ => bf ScoreWitness.keyLatent) := by
  intro i atResult
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vto_copy_4") _ _ i atResult]
  dsimp only
  rw [source i (by omega),read_fp]
  change bf (FP.cast .bf16 .ieeeValue addedGamma)=_
  exact congrArg bf ScoreWitness.gamma_rounds

theorem original_source :
    (code "" 512).surfaceBody =
      ((Kernels.original.surfaceBody.drop 65).take 5) := rfl

#axiomsClean original_source
theorem candidate_source :
    (code "candidate_" 512).surfaceBody =
      ((Kernels.candidate.surfaceBody.drop 65).take 5) := rfl

#axiomsClean candidate_source

#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionStep13
