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

def widthCandidate51 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  triton {
    r51_z = tl.arange($(rows))
    r51_value = tl.where((r51_z % $(256)) < $(192), tl.load($(candidate_vmm_1_ptr) + ((((((((r51_z / $(2048)) % $(256)) * $(1536)) + (((r51_z / $(256)) % $(8)) * $(192)) + ((r51_z % $(256)) - $(0))) / $(196608)) % $(2)) * $(262144)) + (((((((r51_z / $(2048)) % $(256)) * $(1536)) + (((r51_z / $(256)) % $(8)) * $(192)) + ((r51_z % $(256)) - $(0))) / $(1536)) % $(128)) * $(2048)) + (((((((r51_z / $(2048)) % $(256)) * $(1536)) + (((r51_z / $(256)) % $(8)) * $(192)) + ((r51_z % $(256)) - $(0))) / $(192)) % $(8)) * $(256)) + (((((r51_z / $(2048)) % $(256)) * $(1536)) + (((r51_z / $(256)) % $(8)) * $(192)) + ((r51_z % $(256)) - $(0))) % $(192))), dtype=tl.bfloat16), tl.load($(candidate_vcat_ptr) + ((((((((r51_z / $(2048)) % $(256)) * $(512)) + (((r51_z / $(256)) % $(8)) * $(64)) + ((r51_z % $(256)) - $(192))) / $(65536)) % $(2)) * $(65536)) + (((((((r51_z / $(2048)) % $(256)) * $(512)) + (((r51_z / $(256)) % $(8)) * $(64)) + ((r51_z % $(256)) - $(192))) / $(64)) % $(8)) * $(8192)) + (((((((r51_z / $(2048)) % $(256)) * $(512)) + (((r51_z / $(256)) % $(8)) * $(64)) + ((r51_z % $(256)) - $(192))) / $(512)) % $(128)) * $(64)) + (((((r51_z / $(2048)) % $(256)) * $(512)) + (((r51_z / $(256)) % $(8)) * $(64)) + ((r51_z % $(256)) - $(192))) % $(64))), dtype=tl.bfloat16))
    r51_value = r51_value.to(tl.bfloat16)
    r51_value = tl.broadcast_to(r51_value, [$(rows)])
    tl.store($(candidate_vcat_2_ptr) + r51_z, r51_value)
  }

theorem widthCandidate51_exact : widthCandidate51 524288=candidate51 := rfl

def runCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate51 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vmm_1") (read1 : 131072≤b "candidate_vcat") (fit : rows≤524288) (out : rows≤b "candidate_vcat_2") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate51 rows).surfaceBody s := by
  simp [widthCandidate51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_2" ∨ rows ≤ i) :
    (runCandidate51 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate51]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_2" _ _ r i outside

#axiomsClean widthCandidate51_exact
#axiomsClean safeCandidate51
#axiomsClean frameCandidate51

def widthCandidate52 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  triton {
    r52_z = tl.arange($(rows))
    r52_value = tl.where((r52_z % $(256)) < $(192), tl.load($(candidate_vbmm_ptr) + ((((((((r52_z / $(2048)) % $(256)) * $(1536)) + (((r52_z / $(256)) % $(8)) * $(192)) + ((r52_z % $(256)) - $(0))) / $(1536)) % $(256)) * $(1536)) + (((((((r52_z / $(2048)) % $(256)) * $(1536)) + (((r52_z / $(256)) % $(8)) * $(192)) + ((r52_z % $(256)) - $(0))) / $(192)) % $(8)) * $(192)) + (((((r52_z / $(2048)) % $(256)) * $(1536)) + (((r52_z / $(256)) % $(8)) * $(192)) + ((r52_z % $(256)) - $(0))) % $(192))), dtype=tl.bfloat16), tl.load($(candidate_vcat_1_ptr) + ((((((((r52_z / $(2048)) % $(256)) * $(64)) + ((r52_z % $(256)) - $(192))) / $(8192)) % $(2)) * $(8192)) + (((((((r52_z / $(2048)) % $(256)) * $(64)) + ((r52_z % $(256)) - $(192))) / $(64)) % $(128)) * $(64)) + (((((r52_z / $(2048)) % $(256)) * $(64)) + ((r52_z % $(256)) - $(192))) % $(64))), dtype=tl.bfloat16))
    r52_value = r52_value.to(tl.bfloat16)
    r52_value = tl.broadcast_to(r52_value, [$(rows)])
    tl.store($(candidate_vcat_3_ptr) + r52_z, r52_value)
  }

theorem widthCandidate52_exact : widthCandidate52 524288=candidate52 := rfl

def runCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate52 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 393216≤b "candidate_vbmm") (read1 : 16384≤b "candidate_vcat_1") (fit : rows≤524288) (out : rows≤b "candidate_vcat_3") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate52 rows).surfaceBody s := by
  simp [widthCandidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_3" ∨ rows ≤ i) :
    (runCandidate52 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate52]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_3" _ _ r i outside

#axiomsClean widthCandidate52_exact
#axiomsClean safeCandidate52
#axiomsClean frameCandidate52

def widthCandidate53 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  triton {
    r53_z = tl.arange($(rows))
    r53_value = tl.load($(candidate_vcat_2_ptr) + ((((r53_z / $(256)) % $(128)) * $(2048)) + (((r53_z / $(32768)) % $(8)) * $(256)) + (r53_z % $(256))), dtype=tl.bfloat16)
    r53_value = r53_value.to(tl.float32)
    r53_value = tl.broadcast_to(r53_value, [$(rows)])
    tl.store($(candidate_vto_copy_20_ptr) + r53_z, r53_value)
  }

theorem widthCandidate53_exact : widthCandidate53 262144=candidate53 := rfl

def runCandidate53 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate53 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate53,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate53 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vcat_2") (fit : rows≤262144) (out : rows≤b "candidate_vto_copy_20") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate53 rows).surfaceBody s := by
  simp [widthCandidate53,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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

theorem frameCandidate53 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_20" ∨ rows ≤ i) :
    (runCandidate53 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate53]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_20" _ _ r i outside

#axiomsClean widthCandidate53_exact
#axiomsClean safeCandidate53
#axiomsClean frameCandidate53

def widthCandidate54 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  triton {
    r54_z = tl.arange($(rows))
    r54_value = tl.load($(candidate_vcat_3_ptr) + ((((r54_z / $(256)) % $(128)) * $(2048)) + (((r54_z / $(32768)) % $(8)) * $(256)) + (r54_z % $(256))), dtype=tl.bfloat16)
    r54_value = r54_value.to(tl.float32)
    r54_value = tl.broadcast_to(r54_value, [$(rows)])
    tl.store($(candidate_vto_copy_21_ptr) + r54_z, r54_value)
  }

theorem widthCandidate54_exact : widthCandidate54 262144=candidate54 := rfl

def runCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate54 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vcat_3") (fit : rows≤262144) (out : rows≤b "candidate_vto_copy_21") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate54 rows).surfaceBody s := by
  simp [widthCandidate54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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

theorem frameCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_21" ∨ rows ≤ i) :
    (runCandidate54 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate54]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_21" _ _ r i outside

#axiomsClean widthCandidate54_exact
#axiomsClean safeCandidate54
#axiomsClean frameCandidate54

def widthCandidate64 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  triton {
    r64_z = tl.arange($(rows))
    r64_value = tl.load($(candidate_vcat_2_ptr) + ((((r64_z / $(256)) % $(128)) * $(2048)) + (((r64_z / $(32768)) % $(8)) * $(256)) + (r64_z % $(256)) + $(262144)), dtype=tl.bfloat16)
    r64_value = r64_value.to(tl.float32)
    r64_value = tl.broadcast_to(r64_value, [$(rows)])
    tl.store($(candidate_vto_copy_23_ptr) + r64_z, r64_value)
  }

theorem widthCandidate64_exact : widthCandidate64 262144=candidate64 := rfl

def runCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate64 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate64,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vcat_2") (fit : rows≤262144) (out : rows≤b "candidate_vto_copy_23") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate64 rows).surfaceBody s := by
  simp [widthCandidate64,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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

theorem frameCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_23" ∨ rows ≤ i) :
    (runCandidate64 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate64]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_23" _ _ r i outside

#axiomsClean widthCandidate64_exact
#axiomsClean safeCandidate64
#axiomsClean frameCandidate64

def widthCandidate65 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  triton {
    r65_z = tl.arange($(rows))
    r65_value = tl.load($(candidate_vcat_3_ptr) + ((((r65_z / $(256)) % $(128)) * $(2048)) + (((r65_z / $(32768)) % $(8)) * $(256)) + (r65_z % $(256)) + $(262144)), dtype=tl.bfloat16)
    r65_value = r65_value.to(tl.float32)
    r65_value = tl.broadcast_to(r65_value, [$(rows)])
    tl.store($(candidate_vto_copy_24_ptr) + r65_z, r65_value)
  }

theorem widthCandidate65_exact : widthCandidate65 262144=candidate65 := rfl

def runCandidate65 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate65 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate65 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vcat_3") (fit : rows≤262144) (out : rows≤b "candidate_vto_copy_24") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate65 rows).surfaceBody s := by
  simp [widthCandidate65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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

theorem frameCandidate65 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_24" ∨ rows ≤ i) :
    (runCandidate65 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate65]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_24" _ _ r i outside

#axiomsClean widthCandidate65_exact
#axiomsClean safeCandidate65
#axiomsClean frameCandidate65

end

end VeriTile.Triton.FP.HD256NonAbsorbScore
