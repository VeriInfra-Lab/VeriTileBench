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

def widthOriginal3 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vsigmoid_ptr : RegionName := "vsigmoid"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = tl.sigmoid(tl.load($(vto_copy_ptr) + ((((r3_z / $(16)) % $(32)) * $(16)) + (r3_z % $(16))), dtype=tl.float32))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(vsigmoid_ptr) + r3_z, r3_value)
  }

theorem widthOriginal3_exact : widthOriginal3 512=original3 := rfl

def runOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512≤b "vto_copy") (fit : rows≤512) (out : rows≤b "vsigmoid") :
    Safety.traceSafeList (model rest) b (widthOriginal3 rows).surfaceBody s := by
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsigmoid" ∨ rows ≤ i) :
    (runOriginal3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal3]
  exact FP.DenseRoundtrip.dense_frame rows "vsigmoid" _ _ r i outside

#axiomsClean safeOriginal3
#axiomsClean frameOriginal3

def widthCandidate3 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = tl.sigmoid(tl.load($(candidate_vto_copy_ptr) + ((((r3_z / $(16)) % $(32)) * $(16)) + (r3_z % $(16))), dtype=tl.float32))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(candidate_vsigmoid_ptr) + r3_z, r3_value)
  }

theorem widthCandidate3_exact : widthCandidate3 512=candidate3 := rfl

def runCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512≤b "candidate_vto_copy") (fit : rows≤512) (out : rows≤b "candidate_vsigmoid") :
    Safety.traceSafeList (model rest) b (widthCandidate3 rows).surfaceBody s := by
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsigmoid" ∨ rows ≤ i) :
    (runCandidate3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate3]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vsigmoid" _ _ r i outside

#axiomsClean safeCandidate3
#axiomsClean frameCandidate3

theorem values3 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤512)
    (same0 : ∀ off, off<512 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off)
    (j : Fin rows) :
    (runOriginal3 rest rows s).val.mem "vsigmoid" j.val =
      (runCandidate3 rest rows t).val.mem "candidate_vsigmoid" j.val := by
  have inside := j.isLt
  simp only [runOriginal3,runCandidate3]
  rw [FP.PointwiseScratch.dense_at rows "vsigmoid" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vsigmoid" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values3

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
