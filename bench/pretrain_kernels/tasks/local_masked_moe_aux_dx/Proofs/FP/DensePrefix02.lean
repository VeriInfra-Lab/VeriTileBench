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

def widthOriginal2 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r2_z = tl.arange($(rows))
    r2_value = tl.load($(input0_ptr) + ((((r2_z / $(16)) % $(32)) * $(16)) + (r2_z % $(16))), dtype=tl.bfloat16)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(vto_copy_ptr) + r2_z, r2_value)
  }

theorem widthOriginal2_exact : widthOriginal2 512=original2 := rfl

def runOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal2 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512≤b "input0") (fit : rows≤512) (out : rows≤b "vto_copy") :
    Safety.traceSafeList (model rest) b (widthOriginal2 rows).surfaceBody s := by
  simp [widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy" ∨ rows ≤ i) :
    (runOriginal2 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal2]
  exact FP.DenseRoundtrip.dense_frame rows "vto_copy" _ _ r i outside

#axiomsClean safeOriginal2
#axiomsClean frameOriginal2

def widthCandidate2 (rows : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r2_z = tl.arange($(rows))
    r2_value = tl.load($(input0_ptr) + ((((r2_z / $(16)) % $(32)) * $(16)) + (r2_z % $(16))), dtype=tl.bfloat16)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(candidate_vto_copy_ptr) + r2_z, r2_value)
  }

theorem widthCandidate2_exact : widthCandidate2 512=candidate2 := rfl

def runCandidate2 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate2 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate2 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512≤b "input0") (fit : rows≤512) (out : rows≤b "candidate_vto_copy") :
    Safety.traceSafeList (model rest) b (widthCandidate2 rows).surfaceBody s := by
  simp [widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate2 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy" ∨ rows ≤ i) :
    (runCandidate2 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate2]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vto_copy" _ _ r i outside

#axiomsClean safeCandidate2
#axiomsClean frameCandidate2

theorem values2 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤512)
    (same0 : ∀ off, off<512 → s.mem "input0" off=t.mem "input0" off)
    (j : Fin rows) :
    (runOriginal2 rest rows s).val.mem "vto_copy" j.val =
      (runCandidate2 rest rows t).val.mem "candidate_vto_copy" j.val := by
  have inside := j.isLt
  simp only [runOriginal2,runCandidate2]
  rw [FP.PointwiseScratch.dense_at rows "vto_copy" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values2

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
