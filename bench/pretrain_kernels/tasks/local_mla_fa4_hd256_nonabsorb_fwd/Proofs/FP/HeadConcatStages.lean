import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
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
    r52_value = tl.where((r52_z % $(256)) < $(192), tl.load($(vmm_1_ptr) + ((((((((r52_z / $(batchStride)) % $(2)) * $(batchStride)) + (((r52_z / $(256)) % $(128)) * $(2048)) + (((r52_z / $(headStride)) % $(8)) * $(256)) + ((r52_z % $(256)) - $(0))) / $(batchStride)) % $(2)) * $(batchStride)) + (((((((r52_z / $(batchStride)) % $(2)) * $(batchStride)) + (((r52_z / $(256)) % $(128)) * $(2048)) + (((r52_z / $(headStride)) % $(8)) * $(256)) + ((r52_z % $(256)) - $(0))) / $(2048)) % $(128)) * $(2048)) + (((((r52_z / $(batchStride)) % $(2)) * $(batchStride)) + (((r52_z / $(256)) % $(128)) * $(2048)) + (((r52_z / $(headStride)) % $(8)) * $(256)) + ((r52_z % $(256)) - $(0))) % $(2048))), dtype=tl.bfloat16), tl.load($(vcat_ptr) + ((((r52_z / $(batchStride)) % $(2)) * $(65536)) + (((r52_z / $(headStride)) % $(8)) * $(8192)) + (((r52_z / $(256)) % $(128)) * $(64)) + (((r52_z % $(256)) - $(192)) % $(64))), dtype=tl.bfloat16))
    r52_value = r52_value.to(tl.bfloat16)
    r52_value = tl.broadcast_to(r52_value, [$(rows)])
    tl.store($(vcat_2_ptr) + r52_z, r52_value)
  }

theorem widthOriginal52_exact : addressedOriginal52 262144 32768 524288=original52 := rfl

def runOriginal52At (rest : Algebra Word) (batchStride : Nat) (headStride : Nat) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (addressedOriginal52 batchStride headStride rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [addressedOriginal52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal52At (rest : Algebra Word) (batchStride : Nat) (headStride : Nat) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (eqbatchStride : batchStride=262144) (eqheadStride : headStride=32768) (read0 : 524288≤b "vmm_1") (read1 : 131072≤b "vcat") (fit : rows≤524288) (out : rows≤b "vcat_2") :
    Safety.traceSafeList (projectionModel rest) b (addressedOriginal52 batchStride headStride rows).surfaceBody s := by
  simp [addressedOriginal52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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

abbrev widthOriginal52 := addressedOriginal52 262144 32768
abbrev runOriginal52 (rest : Algebra Word) := runOriginal52At rest 262144 32768
theorem safeOriginal52 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "vmm_1") (read1 : 131072≤b "vcat") (fit : rows≤524288) (out : rows≤b "vcat_2") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal52 rows).surfaceBody s :=
  safeOriginal52At rest 262144 32768 rows s b rfl rfl read0 read1 fit out

theorem frameOriginal52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_2" ∨ rows ≤ i) :
    (runOriginal52 rest rows s).val.mem r i=s.mem r i :=
  frameOriginal52At rest 262144 32768 rows s r i outside

#axiomsClean widthOriginal52_exact
#axiomsClean safeOriginal52
#axiomsClean frameOriginal52

def addressedOriginal53 (batchStride : Nat) (headStride : Nat) (projectionBatch : Nat) (rows : Nat) : ComputeKernel :=
  let vmm_3_ptr : RegionName := "vmm_3"
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcat_3_ptr : RegionName := "vcat_3"
  triton {
    r53_z = tl.arange($(rows))
    r53_value = tl.where((r53_z % $(256)) < $(192), tl.load($(vmm_3_ptr) + ((((((((r53_z / $(batchStride)) % $(2)) * $(projectionBatch)) + (((r53_z / $(256)) % $(128)) * $(3584)) + (((r53_z / $(headStride)) % $(8)) * $(448)) + ((r53_z % $(256)) - $(0))) / $(projectionBatch)) % $(2)) * $(projectionBatch)) + (((((((r53_z / $(batchStride)) % $(2)) * $(projectionBatch)) + (((r53_z / $(256)) % $(128)) * $(3584)) + (((r53_z / $(headStride)) % $(8)) * $(448)) + ((r53_z % $(256)) - $(0))) / $(3584)) % $(128)) * $(3584)) + (((((r53_z / $(batchStride)) % $(2)) * $(projectionBatch)) + (((r53_z / $(256)) % $(128)) * $(3584)) + (((r53_z / $(headStride)) % $(8)) * $(448)) + ((r53_z % $(256)) - $(0))) % $(3584))), dtype=tl.bfloat16), tl.load($(vcat_1_ptr) + ((((r53_z / $(batchStride)) % $(2)) * $(8192)) + (((r53_z / $(256)) % $(128)) * $(64)) + (((r53_z % $(256)) - $(192)) % $(64))), dtype=tl.bfloat16))
    r53_value = r53_value.to(tl.bfloat16)
    r53_value = tl.broadcast_to(r53_value, [$(rows)])
    tl.store($(vcat_3_ptr) + r53_z, r53_value)
  }

theorem widthOriginal53_exact : addressedOriginal53 262144 32768 458752 524288=original53 := rfl

def runOriginal53At (rest : Algebra Word) (batchStride : Nat) (headStride : Nat) (projectionBatch : Nat) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (addressedOriginal53 batchStride headStride projectionBatch rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [addressedOriginal53,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal53At (rest : Algebra Word) (batchStride : Nat) (headStride : Nat) (projectionBatch : Nat) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (eqbatchStride : batchStride=262144) (eqheadStride : headStride=32768) (eqprojectionBatch : projectionBatch=458752) (read0 : 917504≤b "vmm_3") (read1 : 16384≤b "vcat_1") (fit : rows≤524288) (out : rows≤b "vcat_3") :
    Safety.traceSafeList (projectionModel rest) b (addressedOriginal53 batchStride headStride projectionBatch rows).surfaceBody s := by
  simp [addressedOriginal53,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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

abbrev widthOriginal53 := addressedOriginal53 262144 32768 458752
abbrev runOriginal53 (rest : Algebra Word) := runOriginal53At rest 262144 32768 458752
theorem safeOriginal53 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 917504≤b "vmm_3") (read1 : 16384≤b "vcat_1") (fit : rows≤524288) (out : rows≤b "vcat_3") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal53 rows).surfaceBody s :=
  safeOriginal53At rest 262144 32768 458752 rows s b rfl rfl rfl read0 read1 fit out

theorem frameOriginal53 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_3" ∨ rows ≤ i) :
    (runOriginal53 rest rows s).val.mem r i=s.mem r i :=
  frameOriginal53At rest 262144 32768 458752 rows s r i outside

#axiomsClean widthOriginal53_exact
#axiomsClean safeOriginal53
#axiomsClean frameOriginal53

end

end VeriTile.Triton.FP.HD256NonAbsorbScore
