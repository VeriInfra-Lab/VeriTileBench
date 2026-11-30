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

def widthOriginal11 (rows : Nat) : ComputeKernel :=
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = tl.full([], $(0), dtype=tl.int64)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(vto_copy_1_ptr) + r11_z, r11_value)
  }

theorem widthOriginal11_exact : widthOriginal11 512=original11 := rfl

def runOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal11 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows ≤ 512) (out : rows ≤ b "vto_copy_1") :
    Safety.traceSafeList (model rest) b (widthOriginal11 rows).surfaceBody s := by
  simp [widthOriginal11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_1" ∨ rows ≤ i) :
    (runOriginal11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal11]
  exact FP.DenseRoundtrip.dense_frame rows "vto_copy_1" _ _ r i outside

#axiomsClean safeOriginal11
#axiomsClean frameOriginal11

def widthCandidate11 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = tl.full([], $(0), dtype=tl.int64)
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(candidate_vto_copy_1_ptr) + r11_z, r11_value)
  }

theorem widthCandidate11_exact : widthCandidate11 512=candidate11 := rfl

def runCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate11 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows ≤ 512) (out : rows ≤ b "candidate_vto_copy_1") :
    Safety.traceSafeList (model rest) b (widthCandidate11 rows).surfaceBody s := by
  simp [widthCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_1" ∨ rows ≤ i) :
    (runCandidate11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate11]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vto_copy_1" _ _ r i outside

#axiomsClean safeCandidate11
#axiomsClean frameCandidate11

theorem values11 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 512)

    (j : Fin rows) :
    (runOriginal11 rest rows s).val.mem "vto_copy_1" j.val =
      (runCandidate11 rest rows t).val.mem "candidate_vto_copy_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal11,runCandidate11]
  rw [FP.PointwiseScratch.dense_at rows "vto_copy_1" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vto_copy_1" _ _ _ inside]
  try dsimp only
  try rfl

#axiomsClean values11

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
