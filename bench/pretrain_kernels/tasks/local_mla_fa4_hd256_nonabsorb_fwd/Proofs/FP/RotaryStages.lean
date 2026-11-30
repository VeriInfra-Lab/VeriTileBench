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

def widthOriginal38 (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vmul_11_ptr : RegionName := "vmul_11"
  triton {
    r38_z = tl.arange($(rows))
    r38_value = (tl.load($(vmm_1_ptr) + ((((r38_z / $(32768)) % $(2)) * $(262144)) + (((r38_z / $(32)) % $(128)) * $(2048)) + (((r38_z / $(4096)) % $(8)) * $(256)) + ((r38_z % $(32)) * $(2)) + $(192)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r38_value = r38_value.to(tl.bfloat16)
    r38_value = tl.broadcast_to(r38_value, [$(rows)])
    tl.store($(vmul_11_ptr) + r38_z, r38_value)
  }

theorem widthOriginal38_exact : widthOriginal38 65536=original38 := rfl

def runOriginal38 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthOriginal38 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal38 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "vmm_1") (fit : rows≤65536) (out : rows≤b "vmul_11") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal38 rows).surfaceBody s := by
  simp [widthOriginal38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal38 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_11" ∨ rows ≤ i) :
    (runOriginal38 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal38]
  exact DenseRoundtrip.dense_frame rows "vmul_11" _ _ r i outside

#axiomsClean widthOriginal38_exact
#axiomsClean safeOriginal38
#axiomsClean frameOriginal38

def widthOriginal39 (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vmul_12_ptr : RegionName := "vmul_12"
  triton {
    r39_z = tl.arange($(rows))
    r39_value = (tl.load($(vmm_1_ptr) + ((((r39_z / $(32768)) % $(2)) * $(262144)) + (((r39_z / $(32)) % $(128)) * $(2048)) + (((r39_z / $(4096)) % $(8)) * $(256)) + ((r39_z % $(32)) * $(2)) + $(193)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r39_value = r39_value.to(tl.bfloat16)
    r39_value = tl.broadcast_to(r39_value, [$(rows)])
    tl.store($(vmul_12_ptr) + r39_z, r39_value)
  }

theorem widthOriginal39_exact : widthOriginal39 65536=original39 := rfl

def runOriginal39 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthOriginal39 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal39 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "vmm_1") (fit : rows≤65536) (out : rows≤b "vmul_12") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal39 rows).surfaceBody s := by
  simp [widthOriginal39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal39 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_12" ∨ rows ≤ i) :
    (runOriginal39 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal39]
  exact DenseRoundtrip.dense_frame rows "vmul_12" _ _ r i outside

#axiomsClean widthOriginal39_exact
#axiomsClean safeOriginal39
#axiomsClean frameOriginal39

def widthOriginal41 (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vmul_13_ptr : RegionName := "vmul_13"
  triton {
    r41_z = tl.arange($(rows))
    r41_value = (tl.load($(vmm_1_ptr) + ((((r41_z / $(32768)) % $(2)) * $(262144)) + (((r41_z / $(32)) % $(128)) * $(2048)) + (((r41_z / $(4096)) % $(8)) * $(256)) + ((r41_z % $(32)) * $(2)) + $(193)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r41_value = r41_value.to(tl.bfloat16)
    r41_value = tl.broadcast_to(r41_value, [$(rows)])
    tl.store($(vmul_13_ptr) + r41_z, r41_value)
  }

theorem widthOriginal41_exact : widthOriginal41 65536=original41 := rfl

def runOriginal41 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthOriginal41 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal41 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "vmm_1") (fit : rows≤65536) (out : rows≤b "vmul_13") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal41 rows).surfaceBody s := by
  simp [widthOriginal41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal41 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_13" ∨ rows ≤ i) :
    (runOriginal41 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal41]
  exact DenseRoundtrip.dense_frame rows "vmul_13" _ _ r i outside

#axiomsClean widthOriginal41_exact
#axiomsClean safeOriginal41
#axiomsClean frameOriginal41

def widthOriginal42 (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vmul_14_ptr : RegionName := "vmul_14"
  triton {
    r42_z = tl.arange($(rows))
    r42_value = (tl.load($(vmm_1_ptr) + ((((r42_z / $(32768)) % $(2)) * $(262144)) + (((r42_z / $(32)) % $(128)) * $(2048)) + (((r42_z / $(4096)) % $(8)) * $(256)) + ((r42_z % $(32)) * $(2)) + $(192)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r42_value = r42_value.to(tl.bfloat16)
    r42_value = tl.broadcast_to(r42_value, [$(rows)])
    tl.store($(vmul_14_ptr) + r42_z, r42_value)
  }

theorem widthOriginal42_exact : widthOriginal42 65536=original42 := rfl

def runOriginal42 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthOriginal42 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal42,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal42 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "vmm_1") (fit : rows≤65536) (out : rows≤b "vmul_14") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal42 rows).surfaceBody s := by
  simp [widthOriginal42,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal42 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_14" ∨ rows ≤ i) :
    (runOriginal42 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal42]
  exact DenseRoundtrip.dense_frame rows "vmul_14" _ _ r i outside

#axiomsClean widthOriginal42_exact
#axiomsClean safeOriginal42
#axiomsClean frameOriginal42

def widthCandidate35 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vmul_11_ptr : RegionName := "candidate_vmul_11"
  triton {
    r35_z = tl.arange($(rows))
    r35_value = (tl.load($(candidate_vmm_1_ptr) + ((((r35_z / $(32768)) % $(2)) * $(262144)) + (((r35_z / $(32)) % $(128)) * $(2048)) + (((r35_z / $(4096)) % $(8)) * $(256)) + ((r35_z % $(32)) * $(2)) + $(192)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r35_value = r35_value.to(tl.bfloat16)
    r35_value = tl.broadcast_to(r35_value, [$(rows)])
    tl.store($(candidate_vmul_11_ptr) + r35_z, r35_value)
  }

theorem widthCandidate35_exact : widthCandidate35 65536=candidate35 := rfl

def runCandidate35 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate35 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate35 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vmm_1") (fit : rows≤65536) (out : rows≤b "candidate_vmul_11") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate35 rows).surfaceBody s := by
  simp [widthCandidate35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate35 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_11" ∨ rows ≤ i) :
    (runCandidate35 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate35]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_11" _ _ r i outside

#axiomsClean widthCandidate35_exact
#axiomsClean safeCandidate35
#axiomsClean frameCandidate35

def widthCandidate36 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vmul_12_ptr : RegionName := "candidate_vmul_12"
  triton {
    r36_z = tl.arange($(rows))
    r36_value = (tl.load($(candidate_vmm_1_ptr) + ((((r36_z / $(32768)) % $(2)) * $(262144)) + (((r36_z / $(32)) % $(128)) * $(2048)) + (((r36_z / $(4096)) % $(8)) * $(256)) + ((r36_z % $(32)) * $(2)) + $(193)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r36_value = r36_value.to(tl.bfloat16)
    r36_value = tl.broadcast_to(r36_value, [$(rows)])
    tl.store($(candidate_vmul_12_ptr) + r36_z, r36_value)
  }

theorem widthCandidate36_exact : widthCandidate36 65536=candidate36 := rfl

def runCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate36 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vmm_1") (fit : rows≤65536) (out : rows≤b "candidate_vmul_12") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate36 rows).surfaceBody s := by
  simp [widthCandidate36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_12" ∨ rows ≤ i) :
    (runCandidate36 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate36]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_12" _ _ r i outside

#axiomsClean widthCandidate36_exact
#axiomsClean safeCandidate36
#axiomsClean frameCandidate36

def widthCandidate38 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vmul_13_ptr : RegionName := "candidate_vmul_13"
  triton {
    r38_z = tl.arange($(rows))
    r38_value = (tl.load($(candidate_vmm_1_ptr) + ((((r38_z / $(32768)) % $(2)) * $(262144)) + (((r38_z / $(32)) % $(128)) * $(2048)) + (((r38_z / $(4096)) % $(8)) * $(256)) + ((r38_z % $(32)) * $(2)) + $(193)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r38_value = r38_value.to(tl.bfloat16)
    r38_value = tl.broadcast_to(r38_value, [$(rows)])
    tl.store($(candidate_vmul_13_ptr) + r38_z, r38_value)
  }

theorem widthCandidate38_exact : widthCandidate38 65536=candidate38 := rfl

def runCandidate38 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate38 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate38 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vmm_1") (fit : rows≤65536) (out : rows≤b "candidate_vmul_13") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate38 rows).surfaceBody s := by
  simp [widthCandidate38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate38 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_13" ∨ rows ≤ i) :
    (runCandidate38 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate38]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_13" _ _ r i outside

#axiomsClean widthCandidate38_exact
#axiomsClean safeCandidate38
#axiomsClean frameCandidate38

def widthCandidate39 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vmul_14_ptr : RegionName := "candidate_vmul_14"
  triton {
    r39_z = tl.arange($(rows))
    r39_value = (tl.load($(candidate_vmm_1_ptr) + ((((r39_z / $(32768)) % $(2)) * $(262144)) + (((r39_z / $(32)) % $(128)) * $(2048)) + (((r39_z / $(4096)) % $(8)) * $(256)) + ((r39_z % $(32)) * $(2)) + $(192)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r39_value = r39_value.to(tl.bfloat16)
    r39_value = tl.broadcast_to(r39_value, [$(rows)])
    tl.store($(candidate_vmul_14_ptr) + r39_z, r39_value)
  }

theorem widthCandidate39_exact : widthCandidate39 65536=candidate39 := rfl

def runCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate39 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vmm_1") (fit : rows≤65536) (out : rows≤b "candidate_vmul_14") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate39 rows).surfaceBody s := by
  simp [widthCandidate39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_14" ∨ rows ≤ i) :
    (runCandidate39 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate39]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_14" _ _ r i outside

#axiomsClean widthCandidate39_exact
#axiomsClean safeCandidate39
#axiomsClean frameCandidate39

end

end VeriTile.Triton.FP.HD256NonAbsorbScore
