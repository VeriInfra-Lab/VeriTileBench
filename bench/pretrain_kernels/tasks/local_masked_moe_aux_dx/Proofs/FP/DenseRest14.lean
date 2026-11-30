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

def widthOriginal14 (rows : Nat) : ComputeKernel :=
  let vge_ptr : RegionName := "vge"
  let vbitwise_not_ptr : RegionName := "vbitwise_not"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = (~ tl.load($(vge_ptr) + ((((r14_z / $(8)) % $(4)) * $(8)) + (r14_z % $(8))), dtype=tl.int1))
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(vbitwise_not_ptr) + r14_z, r14_value)
  }

theorem widthOriginal14_exact : widthOriginal14 32=original14 := rfl

def runOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32 ≤ b "vge") (fit : rows ≤ 32) (out : rows ≤ b "vbitwise_not") :
    Safety.traceSafeList (model rest) b (widthOriginal14 rows).surfaceBody s := by
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vbitwise_not" ∨ rows ≤ i) :
    (runOriginal14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal14]
  exact FP.DenseRoundtrip.dense_frame rows "vbitwise_not" _ _ r i outside

#axiomsClean safeOriginal14
#axiomsClean frameOriginal14

def widthCandidate14 (rows : Nat) : ComputeKernel :=
  let candidate_vge_ptr : RegionName := "candidate_vge"
  let candidate_vbitwise_not_ptr : RegionName := "candidate_vbitwise_not"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = (~ tl.load($(candidate_vge_ptr) + ((((r14_z / $(8)) % $(4)) * $(8)) + (r14_z % $(8))), dtype=tl.int1))
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(candidate_vbitwise_not_ptr) + r14_z, r14_value)
  }

theorem widthCandidate14_exact : widthCandidate14 32=candidate14 := rfl

def runCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32 ≤ b "candidate_vge") (fit : rows ≤ 32) (out : rows ≤ b "candidate_vbitwise_not") :
    Safety.traceSafeList (model rest) b (widthCandidate14 rows).surfaceBody s := by
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vbitwise_not" ∨ rows ≤ i) :
    (runCandidate14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate14]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vbitwise_not" _ _ r i outside

#axiomsClean safeCandidate14
#axiomsClean frameCandidate14

theorem values14 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 32)
    (same0 : ∀ off, off < 32 → s.mem "vge" off=t.mem "candidate_vge" off)
    (j : Fin rows) :
    (runOriginal14 rest rows s).val.mem "vbitwise_not" j.val =
      (runCandidate14 rest rows t).val.mem "candidate_vbitwise_not" j.val := by
  have inside := j.isLt
  simp only [runOriginal14,runCandidate14]
  rw [FP.PointwiseScratch.dense_at rows "vbitwise_not" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vbitwise_not" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values14

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
