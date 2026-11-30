import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix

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

def widthOriginal0 (rows : Nat) : ComputeKernel :=
  let literal_nan_ptr : RegionName := "literal_nan"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.bitcast(tl.cast($(2143289344), tl.uint32), tl.float32)
    tl.store($(literal_nan_ptr) + r0_z, r0_value)
  }

theorem widthOriginal0_exact : widthOriginal0 1=original0 := rfl

def runOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤1) (out : rows≤b "literal_nan") :
    Safety.traceSafeList (model rest) b (widthOriginal0 rows).surfaceBody s := by
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"literal_nan" ∨ rows ≤ i) :
    (runOriginal0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal0]
  exact FP.DenseRoundtrip.dense_frame rows "literal_nan" _ _ r i outside

#axiomsClean safeOriginal0
#axiomsClean frameOriginal0

def widthCandidate0 (rows : Nat) : ComputeKernel :=
  let candidate_literal_nan_ptr : RegionName := "candidate_literal_nan"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.bitcast(tl.cast($(2143289344), tl.uint32), tl.float32)
    tl.store($(candidate_literal_nan_ptr) + r0_z, r0_value)
  }

theorem widthCandidate0_exact : widthCandidate0 1=candidate0 := rfl

def runCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤1) (out : rows≤b "candidate_literal_nan") :
    Safety.traceSafeList (model rest) b (widthCandidate0 rows).surfaceBody s := by
  simp [widthCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_literal_nan" ∨ rows ≤ i) :
    (runCandidate0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate0]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_literal_nan" _ _ r i outside

#axiomsClean safeCandidate0
#axiomsClean frameCandidate0

theorem values0 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤1)

    (j : Fin rows) :
    (runOriginal0 rest rows s).val.mem "literal_nan" j.val =
      (runCandidate0 rest rows t).val.mem "candidate_literal_nan" j.val := by
  have inside := j.isLt
  simp only [runOriginal0,runCandidate0]
  rw [FP.PointwiseScratch.dense_at rows "literal_nan" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_literal_nan" _ _ _ inside]
  try dsimp only
  try rfl

#axiomsClean values0

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
