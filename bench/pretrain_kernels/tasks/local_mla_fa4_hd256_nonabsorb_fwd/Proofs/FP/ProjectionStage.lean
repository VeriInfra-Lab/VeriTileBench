import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_fwd.ScoreWitness (positiveZero projectionScale zero_projection)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def projectionRest (rest : Algebra Word) : Algebra Word :=
  {rest with literal := fun p d x =>
    if x = 0.02209708691207961 then store32 projectionScale else rest.literal p d x}

abbrev projectionModel (rest : Algebra Word) : Algebra Word :=
  NonAbsorbWideScore.model (projectionRest rest)

theorem projection_literal (rest : Algebra Word) (p : Option ComputeDType) :
    (projectionModel rest).literal p .real 0.02209708691207961 = store32 projectionScale := by
  norm_num [projectionModel, projectionRest, NonAbsorbWideScore.model,
    NonAbsorbWideScore.arithmetic, NonAbsorbWideScore.elementary, NonAbsorbWideScore.literals,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FA4MLA.arithmetic, FA4MLA.elementary, PermuteProbabilityPair.model, PermutePair.profile]

def widthOriginal8 (rows : Nat) : ComputeKernel :=
  let parameter6_ptr : RegionName := "parameter6"
  let vmul_6_ptr : RegionName := "vmul_6"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = (tl.load($(parameter6_ptr) + ((((r8_z / $(2048)) % $(512)) * $(2048)) + (r8_z % $(2048))), dtype=tl.float32) * 0.02209708691207961)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(vmul_6_ptr) + r8_z, r8_value)
  }

theorem widthOriginal8_exact : widthOriginal8 1048576=original8 := rfl

def runOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthOriginal8 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 1048576≤b "parameter6") (fit : rows≤1048576) (out : rows≤b "vmul_6") :
    Safety.traceSafeList (projectionModel rest) b (widthOriginal8 rows).surfaceBody s := by
  simp [widthOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vmul_6" ∨ rows ≤ i) :
    (runOriginal8 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal8]
  exact DenseRoundtrip.dense_frame rows "vmul_6" _ _ r i outside

#axiomsClean widthOriginal8_exact
#axiomsClean safeOriginal8
#axiomsClean frameOriginal8

theorem zero_projectionOriginal (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 1048576)
    (source : ∀ i < 1048576, s.mem "parameter6" i = Cell.mk .real (store32 positiveZero))
    (i : Nat) (inside : i < rows) :
    (runOriginal8 rest rows s).val.mem "vmul_6" i = Cell.mk .real (store32 positiveZero) := by
  simp only [runOriginal8]
  rw [PointwiseScratch.dense_at rows "vmul_6" _ _ i inside]
  dsimp only
  have index : i / 2048 % 512 * 2048 + i % 2048 = i := by
    have row : i / 2048 < 512 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index, source i (inside.trans_le fit)]
  rw [projection_literal]
  change Cell.mk .real (store32 (FP.mul .ieeeValue positiveZero projectionScale)) = _
  rw [zero_projection.1]

#axiomsClean zero_projectionOriginal

def widthCandidate8 (rows : Nat) : ComputeKernel :=
  let parameter6_ptr : RegionName := "parameter6"
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = (tl.load($(parameter6_ptr) + ((((r8_z / $(2048)) % $(512)) * $(2048)) + (r8_z % $(2048))), dtype=tl.float32) * 0.02209708691207961)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(candidate_vmul_6_ptr) + r8_z, r8_value)
  }

theorem widthCandidate8_exact : widthCandidate8 1048576=candidate8 := rfl

def runCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate8 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 1048576≤b "parameter6") (fit : rows≤1048576) (out : rows≤b "candidate_vmul_6") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate8 rows).surfaceBody s := by
  simp [widthCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vmul_6" ∨ rows ≤ i) :
    (runCandidate8 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate8]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_6" _ _ r i outside

#axiomsClean widthCandidate8_exact
#axiomsClean safeCandidate8
#axiomsClean frameCandidate8

theorem zero_projectionCandidate (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 1048576)
    (source : ∀ i < 1048576, s.mem "parameter6" i = Cell.mk .real (store32 positiveZero))
    (i : Nat) (inside : i < rows) :
    (runCandidate8 rest rows s).val.mem "candidate_vmul_6" i = Cell.mk .real (store32 positiveZero) := by
  simp only [runCandidate8]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_6" _ _ i inside]
  dsimp only
  have index : i / 2048 % 512 * 2048 + i % 2048 = i := by
    have row : i / 2048 < 512 := by omega
    rw [Nat.mod_eq_of_lt row]
    omega
  rw [index, source i (inside.trans_le fit)]
  rw [projection_literal]
  change Cell.mk .real (store32 (FP.mul .ieeeValue positiveZero projectionScale)) = _
  rw [zero_projection.1]

#axiomsClean zero_projectionCandidate

#axiomsClean projection_literal

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
