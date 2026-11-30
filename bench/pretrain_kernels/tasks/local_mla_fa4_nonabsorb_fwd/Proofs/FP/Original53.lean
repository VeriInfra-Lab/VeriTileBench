import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def addressedOriginal53 (batchStride : Nat) (headStride : Nat) (projectionBatch : Nat) (rows : Nat) : ComputeKernel :=
  let vmm_3_ptr : RegionName := "vmm_3"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcat_3_ptr : RegionName := "vcat_3"
  triton {
    r53_z = tl.arange($(rows))
    r53_value = tl.where((r53_z % $(192)) < $(128), tl.load($(vmm_3_ptr) + ((((((((r53_z / $(batchStride)) % $(2)) * $(projectionBatch)) + (((r53_z / $(192)) % $(128)) * $(2048)) + (((r53_z / $(headStride)) % $(8)) * $(256)) + ((r53_z % $(192)) - $(0))) / $(projectionBatch)) % $(2)) * $(projectionBatch)) + (((((((r53_z / $(batchStride)) % $(2)) * $(projectionBatch)) + (((r53_z / $(192)) % $(128)) * $(2048)) + (((r53_z / $(headStride)) % $(8)) * $(256)) + ((r53_z % $(192)) - $(0))) / $(2048)) % $(128)) * $(2048)) + (((((r53_z / $(batchStride)) % $(2)) * $(projectionBatch)) + (((r53_z / $(192)) % $(128)) * $(2048)) + (((r53_z / $(headStride)) % $(8)) * $(256)) + ((r53_z % $(192)) - $(0))) % $(2048))), dtype=tl.bfloat16), tl.load($(vcat_1_ptr) + ((((r53_z / $(batchStride)) % $(2)) * $(8192)) + (((r53_z / $(192)) % $(128)) * $(64)) + (((r53_z % $(192)) - $(128)) % $(64))), dtype=tl.bfloat16))
    r53_value = r53_value.to(tl.bfloat16)
    r53_value = tl.broadcast_to(r53_value, [$(rows)])
    tl.store($(vcat_3_ptr) + r53_z, r53_value)
  }

theorem widthOriginal53_exact : addressedOriginal53 196608 24576 262144 393216=original53 := rfl

def runOriginal53At (rest : Algebra Word) (batchStride : Nat) (headStride : Nat) (projectionBatch : Nat) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (addressedOriginal53 batchStride headStride projectionBatch rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [addressedOriginal53,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safeOriginal53At (rest : Algebra Word) (batchStride : Nat) (headStride : Nat) (projectionBatch : Nat) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (eqbatchStride : batchStride=196608) (eqheadStride : headStride=24576) (eqprojectionBatch : projectionBatch=262144) (read0 : 524288≤b "vmm_3") (read1 : 16384≤b "vcat_1") (fit : rows≤393216) (out : rows≤b "vcat_3") :
    Safety.traceSafeList (model rest) b (addressedOriginal53 batchStride headStride projectionBatch rows).surfaceBody s := by
  simp [addressedOriginal53,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  simp only [eqbatchStride,eqheadStride,eqprojectionBatch]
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal53At (rest : Algebra Word) (batchStride : Nat) (headStride : Nat) (projectionBatch : Nat) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_3" ∨ rows ≤ i) :
    (runOriginal53At rest batchStride headStride projectionBatch rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal53At]
  exact DenseRoundtrip.dense_frame rows "vcat_3" _ _ r i outside

abbrev widthOriginal53 := addressedOriginal53 196608 24576 262144
abbrev runOriginal53 (rest : Algebra Word) := runOriginal53At rest 196608 24576 262144
theorem safeOriginal53 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "vmm_3") (read1 : 16384≤b "vcat_1") (fit : rows≤393216) (out : rows≤b "vcat_3") :
    Safety.traceSafeList (model rest) b (widthOriginal53 rows).surfaceBody s :=
  safeOriginal53At rest 196608 24576 262144 rows s b rfl rfl rfl read0 read1 fit out

theorem frameOriginal53 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_3" ∨ rows ≤ i) :
    (runOriginal53 rest rows s).val.mem r i=s.mem r i :=
  frameOriginal53At rest 196608 24576 262144 rows s r i outside

#axiomsClean widthOriginal53_exact
#axiomsClean safeOriginal53
#axiomsClean frameOriginal53
end
end VeriTile.Triton.FP.NonAbsorbWideScore
