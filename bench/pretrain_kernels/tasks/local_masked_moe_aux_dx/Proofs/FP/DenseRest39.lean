import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRestSources

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal39 (rows : Nat) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vadd_1_ptr : RegionName := "vadd_1"
  let vsigmoid_backward_ptr : RegionName := "vsigmoid_backward"
  triton {
    r39_z = tl.arange($(rows))
    r39_value = (tl.load($(vadd_1_ptr) + ((((r39_z / $(16)) % $(32)) * $(16)) + (r39_z % $(16))), dtype=tl.float32) * tl.load($(vsigmoid_ptr) + ((((r39_z / $(16)) % $(32)) * $(16)) + (r39_z % $(16))), dtype=tl.float32) * ($(1) - tl.load($(vsigmoid_ptr) + ((((r39_z / $(16)) % $(32)) * $(16)) + (r39_z % $(16))), dtype=tl.float32)))
    r39_value = r39_value.to(tl.float32)
    r39_value = tl.broadcast_to(r39_value, [$(rows)])
    tl.store($(vsigmoid_backward_ptr) + r39_z, r39_value)
  }

theorem widthOriginal39_exact : widthOriginal39 512=original39 := rfl

def runOriginal39 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal39 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal39 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "vadd_1") (lower1 : 512 ≤ b "vsigmoid") (fit : rows ≤ 512) (out : rows ≤ b "vsigmoid_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal39 rows).surfaceBody s := by
  simp [widthOriginal39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ lower0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal39 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsigmoid_backward" ∨ rows ≤ i) :
    (runOriginal39 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal39]
  exact FP.DenseRoundtrip.dense_frame rows "vsigmoid_backward" _ _ r i outside

#axiomsClean safeOriginal39
#axiomsClean frameOriginal39

def widthCandidate39 (rows : Nat) : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  let candidate_vsigmoid_backward_ptr : RegionName := "candidate_vsigmoid_backward"
  triton {
    r42_z = tl.arange($(rows))
    r42_value = (tl.load($(candidate_vadd_1_ptr) + ((((r42_z / $(16)) % $(32)) * $(16)) + (r42_z % $(16))), dtype=tl.float32) * tl.load($(candidate_vsigmoid_ptr) + ((((r42_z / $(16)) % $(32)) * $(16)) + (r42_z % $(16))), dtype=tl.float32) * ($(1) - tl.load($(candidate_vsigmoid_ptr) + ((((r42_z / $(16)) % $(32)) * $(16)) + (r42_z % $(16))), dtype=tl.float32)))
    r42_value = r42_value.to(tl.float32)
    r42_value = tl.broadcast_to(r42_value, [$(rows)])
    tl.store($(candidate_vsigmoid_backward_ptr) + r42_z, r42_value)
  }

theorem widthCandidate39_exact : widthCandidate39 512=candidate39 := rfl

def runCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate39 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "candidate_vadd_1") (lower1 : 512 ≤ b "candidate_vsigmoid") (fit : rows ≤ 512) (out : rows ≤ b "candidate_vsigmoid_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate39 rows).surfaceBody s := by
  simp [widthCandidate39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ lower0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate39 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsigmoid_backward" ∨ rows ≤ i) :
    (runCandidate39 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate39]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vsigmoid_backward" _ _ r i outside

#axiomsClean safeCandidate39
#axiomsClean frameCandidate39

theorem values39 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 512)
    (same0 : ∀ off, off < 512 → s.mem "vadd_1" off=t.mem "candidate_vadd_1" off) (same1 : ∀ off, off < 512 → s.mem "vsigmoid" off=t.mem "candidate_vsigmoid" off)
    (j : Fin rows) :
    (runOriginal39 rest rows s).val.mem "vsigmoid_backward" j.val =
      (runCandidate39 rest rows t).val.mem "candidate_vsigmoid_backward" j.val := by
  have inside := j.isLt
  simp only [runOriginal39,runCandidate39]
  rw [FP.PointwiseScratch.dense_at rows "vsigmoid_backward" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vsigmoid_backward" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values39

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
