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

def widthOriginal3 (rows : Nat) : ComputeKernel :=
  let parameter2_ptr : RegionName := "parameter2"
  let vmul_2_ptr : RegionName := "vmul_2"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = (tl.load($(parameter2_ptr) + ((((r3_z / $(256)) % $(2048)) * $(256)) + (r3_z % $(256))), dtype=tl.float32) * 0.0625)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(vmul_2_ptr) + r3_z, r3_value)
  }

theorem widthOriginal3_exact : widthOriginal3 524288=original3 := rfl

def runOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthOriginal3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "parameter2") (fit : rows≤524288) (out : rows≤b "vmul_2") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal3 rows).surfaceBody s := by
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_2" ∨ rows ≤ i) :
    (runOriginal3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal3]
  exact DenseRoundtrip.dense_frame rows "vmul_2" _ _ r i outside

#axiomsClean widthOriginal3_exact
#axiomsClean safeOriginal3
#axiomsClean frameOriginal3

def widthOriginal7 (rows : Nat) : ComputeKernel :=
  let parameter5_ptr : RegionName := "parameter5"
  let vmul_5_ptr : RegionName := "vmul_5"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = (tl.load($(parameter5_ptr) + ((((r7_z / $(256)) % $(3584)) * $(256)) + (r7_z % $(256))), dtype=tl.float32) * 0.0625)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(vmul_5_ptr) + r7_z, r7_value)
  }

theorem widthOriginal7_exact : widthOriginal7 917504=original7 := rfl

def runOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthOriginal7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 917504≤b "parameter5") (fit : rows≤917504) (out : rows≤b "vmul_5") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal7 rows).surfaceBody s := by
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_5" ∨ rows ≤ i) :
    (runOriginal7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal7]
  exact DenseRoundtrip.dense_frame rows "vmul_5" _ _ r i outside

#axiomsClean widthOriginal7_exact
#axiomsClean safeOriginal7
#axiomsClean frameOriginal7

def widthOriginal11 (rows : Nat) : ComputeKernel :=
  let vmul_2_ptr : RegionName := "vmul_2"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = tl.load($(vmul_2_ptr) + ((((r11_z / $(256)) % $(2048)) * $(256)) + (r11_z % $(256))), dtype=tl.float32)
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(vto_copy_2_ptr) + r11_z, r11_value)
  }

theorem widthOriginal11_exact : widthOriginal11 524288=original11 := rfl

def runOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthOriginal11 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "vmul_2") (fit : rows≤524288) (out : rows≤b "vto_copy_2") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal11 rows).surfaceBody s := by
  simp [widthOriginal11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_2" ∨ rows ≤ i) :
    (runOriginal11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal11]
  exact DenseRoundtrip.dense_frame rows "vto_copy_2" _ _ r i outside

#axiomsClean widthOriginal11_exact
#axiomsClean safeOriginal11
#axiomsClean frameOriginal11

def widthOriginal14 (rows : Nat) : ComputeKernel :=
  let vmul_5_ptr : RegionName := "vmul_5"
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = tl.load($(vmul_5_ptr) + ((((r14_z / $(256)) % $(3584)) * $(256)) + (r14_z % $(256))), dtype=tl.float32)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(vto_copy_5_ptr) + r14_z, r14_value)
  }

theorem widthOriginal14_exact : widthOriginal14 917504=original14 := rfl

def runOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthOriginal14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 917504≤b "vmul_5") (fit : rows≤917504) (out : rows≤b "vto_copy_5") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal14 rows).surfaceBody s := by
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_5" ∨ rows ≤ i) :
    (runOriginal14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal14]
  exact DenseRoundtrip.dense_frame rows "vto_copy_5" _ _ r i outside

#axiomsClean widthOriginal14_exact
#axiomsClean safeOriginal14
#axiomsClean frameOriginal14

def widthOriginal15 (rows : Nat) : ComputeKernel :=
  let vmul_6_ptr : RegionName := "vmul_6"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = tl.load($(vmul_6_ptr) + ((((r15_z / $(2048)) % $(512)) * $(2048)) + (r15_z % $(2048))), dtype=tl.float32)
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(vto_copy_6_ptr) + r15_z, r15_value)
  }

theorem widthOriginal15_exact : widthOriginal15 1048576=original15 := rfl

def runOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthOriginal15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 1048576≤b "vmul_6") (fit : rows≤1048576) (out : rows≤b "vto_copy_6") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal15 rows).surfaceBody s := by
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_6" ∨ rows ≤ i) :
    (runOriginal15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal15]
  exact DenseRoundtrip.dense_frame rows "vto_copy_6" _ _ r i outside

#axiomsClean widthOriginal15_exact
#axiomsClean safeOriginal15
#axiomsClean frameOriginal15

def widthCandidate3 (rows : Nat) : ComputeKernel :=
  let parameter2_ptr : RegionName := "parameter2"
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = (tl.load($(parameter2_ptr) + ((((r3_z / $(256)) % $(2048)) * $(256)) + (r3_z % $(256))), dtype=tl.float32) * 0.0625)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(candidate_vmul_2_ptr) + r3_z, r3_value)
  }

theorem widthCandidate3_exact : widthCandidate3 524288=candidate3 := rfl

def runCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "parameter2") (fit : rows≤524288) (out : rows≤b "candidate_vmul_2") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate3 rows).surfaceBody s := by
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_2" ∨ rows ≤ i) :
    (runCandidate3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate3]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_2" _ _ r i outside

#axiomsClean widthCandidate3_exact
#axiomsClean safeCandidate3
#axiomsClean frameCandidate3

def widthCandidate7 (rows : Nat) : ComputeKernel :=
  let parameter5_ptr : RegionName := "parameter5"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = (tl.load($(parameter5_ptr) + ((((r7_z / $(256)) % $(3584)) * $(256)) + (r7_z % $(256))), dtype=tl.float32) * 0.0625)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(candidate_vmul_5_ptr) + r7_z, r7_value)
  }

theorem widthCandidate7_exact : widthCandidate7 917504=candidate7 := rfl

def runCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 917504≤b "parameter5") (fit : rows≤917504) (out : rows≤b "candidate_vmul_5") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate7 rows).surfaceBody s := by
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_5" ∨ rows ≤ i) :
    (runCandidate7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate7]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_5" _ _ r i outside

#axiomsClean widthCandidate7_exact
#axiomsClean safeCandidate7
#axiomsClean frameCandidate7

def widthCandidate11 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = tl.load($(candidate_vmul_2_ptr) + ((((r11_z / $(256)) % $(2048)) * $(256)) + (r11_z % $(256))), dtype=tl.float32)
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(candidate_vto_copy_2_ptr) + r11_z, r11_value)
  }

theorem widthCandidate11_exact : widthCandidate11 524288=candidate11 := rfl

def runCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate11 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vmul_2") (fit : rows≤524288) (out : rows≤b "candidate_vto_copy_2") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate11 rows).surfaceBody s := by
  simp [widthCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_2" ∨ rows ≤ i) :
    (runCandidate11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate11]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_2" _ _ r i outside

#axiomsClean widthCandidate11_exact
#axiomsClean safeCandidate11
#axiomsClean frameCandidate11

def widthCandidate14 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = tl.load($(candidate_vmul_5_ptr) + ((((r14_z / $(256)) % $(3584)) * $(256)) + (r14_z % $(256))), dtype=tl.float32)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(candidate_vto_copy_5_ptr) + r14_z, r14_value)
  }

theorem widthCandidate14_exact : widthCandidate14 917504=candidate14 := rfl

def runCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 917504≤b "candidate_vmul_5") (fit : rows≤917504) (out : rows≤b "candidate_vto_copy_5") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate14 rows).surfaceBody s := by
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_5" ∨ rows ≤ i) :
    (runCandidate14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate14]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_5" _ _ r i outside

#axiomsClean widthCandidate14_exact
#axiomsClean safeCandidate14
#axiomsClean frameCandidate14

def widthCandidate15 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = tl.load($(candidate_vmul_6_ptr) + ((((r15_z / $(2048)) % $(512)) * $(2048)) + (r15_z % $(2048))), dtype=tl.float32)
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(candidate_vto_copy_6_ptr) + r15_z, r15_value)
  }

theorem widthCandidate15_exact : widthCandidate15 1048576=candidate15 := rfl

def runCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 1048576≤b "candidate_vmul_6") (fit : rows≤1048576) (out : rows≤b "candidate_vto_copy_6") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate15 rows).surfaceBody s := by
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_6" ∨ rows ≤ i) :
    (runCandidate15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate15]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_6" _ _ r i outside

#axiomsClean widthCandidate15_exact
#axiomsClean safeCandidate15
#axiomsClean frameCandidate15

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
