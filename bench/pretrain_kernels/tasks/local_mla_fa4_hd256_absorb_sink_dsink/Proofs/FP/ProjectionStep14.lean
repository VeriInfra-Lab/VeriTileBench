import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ProjectionStep14

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness (keyWeight projection_weight_rounds)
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

def code (scratch : String) (rows : Nat) : ComputeKernel :=
  let vmul_5_ptr := region scratch "vmul_5"
  let vto_copy_5_ptr := region scratch "vto_copy_5"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = tl.load($(vmul_5_ptr) + ((((r14_z / $(512)) % $(3584)) * $(512)) + (r14_z % $(512))), dtype=tl.float32)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(vto_copy_5_ptr) + r14_z, r14_value)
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
    (read0 : 1835008≤b (region scratch "vmul_5")) (fit : rows≤1835008) (out : rows≤b (region scratch "vto_copy_5")) :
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
    (r : RegionName) (i : Nat) (outside : r≠(region scratch "vto_copy_5") ∨ rows ≤ i) :
    (evaluate scratch rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows (region scratch "vto_copy_5") _ _ r i outside

theorem words (scratch : String) (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 1835008) (source : MemoryAs s (region scratch "vmul_5") 1835008 (fun i=> fp (FP.mul .ieeeValue (WitnessInput.keyHeads i) projectionScale))) :
    MemoryAs (evaluate scratch rest rows s).val (region scratch "vto_copy_5") rows (fun i => bf (if i/512%448=0 ∧ i%512=0 then keyWeight else plus16)) := by
  intro i atResult
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows (region scratch "vto_copy_5") _ _ i atResult]
  dsimp only
  have index : i/512%3584*512+i%512=i := by
    have row : i/512 < 3584 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index]
  rw [source i (by omega),read_fp]
  change bf (FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue (WitnessInput.keyHeads i) projectionScale))=_
  unfold WitnessInput.keyHeads
  split
  · simpa only [if_pos ‹_›] using congrArg bf projection_weight_rounds
  · rw [strict_zero.1,strict_zero.2.2.2.2.2.2.1]

theorem original_source :
    (code "" 1835008).surfaceBody =
      ((Kernels.original.surfaceBody.drop 70).take 5) := rfl

#axiomsClean original_source
theorem candidate_source :
    (code "candidate_" 1835008).surfaceBody =
      ((Kernels.candidate.surfaceBody.drop 70).take 5) := rfl

#axiomsClean candidate_source

#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ProjectionStep14
