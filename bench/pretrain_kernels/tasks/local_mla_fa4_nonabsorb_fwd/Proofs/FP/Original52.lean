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

def addressedOriginal52 (batchStride : Nat) (headStride : Nat) (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vcat_ptr : RegionName := "vcat"
  let vcat_2_ptr : RegionName := "vcat_2"
  triton {
    r52_z = tl.arange($(rows))
    r52_value = tl.where((r52_z % $(192)) < $(128), tl.load($(vmm_1_ptr) + ((((((((r52_z / $(batchStride)) % $(2)) * $(batchStride)) + (((r52_z / $(192)) % $(128)) * $(1536)) + (((r52_z / $(headStride)) % $(8)) * $(192)) + ((r52_z % $(192)) - $(0))) / $(batchStride)) % $(2)) * $(batchStride)) + (((((((r52_z / $(batchStride)) % $(2)) * $(batchStride)) + (((r52_z / $(192)) % $(128)) * $(1536)) + (((r52_z / $(headStride)) % $(8)) * $(192)) + ((r52_z % $(192)) - $(0))) / $(1536)) % $(128)) * $(1536)) + (((((r52_z / $(batchStride)) % $(2)) * $(batchStride)) + (((r52_z / $(192)) % $(128)) * $(1536)) + (((r52_z / $(headStride)) % $(8)) * $(192)) + ((r52_z % $(192)) - $(0))) % $(1536))), dtype=tl.bfloat16), tl.load($(vcat_ptr) + ((((r52_z / $(batchStride)) % $(2)) * $(65536)) + (((r52_z / $(headStride)) % $(8)) * $(8192)) + (((r52_z / $(192)) % $(128)) * $(64)) + (((r52_z % $(192)) - $(128)) % $(64))), dtype=tl.bfloat16))
    r52_value = r52_value.to(tl.bfloat16)
    r52_value = tl.broadcast_to(r52_value, [$(rows)])
    tl.store($(vcat_2_ptr) + r52_z, r52_value)
  }

theorem widthOriginal52_exact : addressedOriginal52 196608 24576 393216=original52 := rfl

def runOriginal52At (rest : Algebra Word) (batchStride : Nat) (headStride : Nat) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (addressedOriginal52 batchStride headStride rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [addressedOriginal52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safeOriginal52At (rest : Algebra Word) (batchStride : Nat) (headStride : Nat) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (eqbatchStride : batchStride=196608) (eqheadStride : headStride=24576) (read0 : 393216≤b "vmm_1") (read1 : 131072≤b "vcat") (fit : rows≤393216) (out : rows≤b "vcat_2") :
    Safety.traceSafeList (model rest) b (addressedOriginal52 batchStride headStride rows).surfaceBody s := by
  simp [addressedOriginal52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  simp only [eqbatchStride,eqheadStride]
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

theorem frameOriginal52At (rest : Algebra Word) (batchStride : Nat) (headStride : Nat) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_2" ∨ rows ≤ i) :
    (runOriginal52At rest batchStride headStride rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal52At]
  exact DenseRoundtrip.dense_frame rows "vcat_2" _ _ r i outside

abbrev widthOriginal52 := addressedOriginal52 196608 24576
abbrev runOriginal52 (rest : Algebra Word) := runOriginal52At rest 196608 24576
theorem safeOriginal52 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 393216≤b "vmm_1") (read1 : 131072≤b "vcat") (fit : rows≤393216) (out : rows≤b "vcat_2") :
    Safety.traceSafeList (model rest) b (widthOriginal52 rows).surfaceBody s :=
  safeOriginal52At rest 196608 24576 rows s b rfl rfl read0 read1 fit out

theorem frameOriginal52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_2" ∨ rows ≤ i) :
    (runOriginal52 rest rows s).val.mem r i=s.mem r i :=
  frameOriginal52At rest 196608 24576 rows s r i outside

#axiomsClean widthOriginal52_exact
#axiomsClean safeOriginal52
#axiomsClean frameOriginal52
end
end VeriTile.Triton.FP.NonAbsorbWideScore
