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

def widthOriginal31 (rows : Nat) : ComputeKernel :=
  let vbitwise_not_ptr : RegionName := "vbitwise_not"
  let vmul_7_ptr : RegionName := "vmul_7"
  let vmul_8_ptr : RegionName := "vmul_8"
  triton {
    r31_z = tl.arange($(rows))
    r31_value = (tl.load($(vmul_7_ptr) + (r31_z % $(16)), dtype=tl.float32) * tl.where(tl.load($(vbitwise_not_ptr) + ((r31_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(rows)])
    tl.store($(vmul_8_ptr) + r31_z, r31_value)
  }

theorem widthOriginal31_exact : widthOriginal31 512=original31 := rfl

def runOriginal31 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal31 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal31,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal31 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16 ≤ b "vmul_7") (lower1 : 32 ≤ b "vbitwise_not") (fit : rows ≤ 512) (out : rows ≤ b "vmul_8") :
    Safety.traceSafeList (model rest) b (widthOriginal31 rows).surfaceBody s := by
  simp [widthOriginal31,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal31 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_8" ∨ rows ≤ i) :
    (runOriginal31 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal31]
  exact FP.DenseRoundtrip.dense_frame rows "vmul_8" _ _ r i outside

#axiomsClean safeOriginal31
#axiomsClean frameOriginal31

def widthCandidate31 (rows : Nat) : ComputeKernel :=
  let candidate_vbitwise_not_ptr : RegionName := "candidate_vbitwise_not"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  triton {
    r34_z = tl.arange($(rows))
    r34_value = (tl.load($(candidate_vmul_8_ptr) + (r34_z % $(16)), dtype=tl.float32) * tl.where(tl.load($(candidate_vbitwise_not_ptr) + ((r34_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r34_value = r34_value.to(tl.float32)
    r34_value = tl.broadcast_to(r34_value, [$(rows)])
    tl.store($(candidate_vmul_9_ptr) + r34_z, r34_value)
  }

theorem widthCandidate31_exact : widthCandidate31 512=candidate31 := rfl

def runCandidate31 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate31 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate31,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate31 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16 ≤ b "candidate_vmul_8") (lower1 : 32 ≤ b "candidate_vbitwise_not") (fit : rows ≤ 512) (out : rows ≤ b "candidate_vmul_9") :
    Safety.traceSafeList (model rest) b (widthCandidate31 rows).surfaceBody s := by
  simp [widthCandidate31,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate31 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_9" ∨ rows ≤ i) :
    (runCandidate31 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate31]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vmul_9" _ _ r i outside

#axiomsClean safeCandidate31
#axiomsClean frameCandidate31

theorem values31 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 512)
    (same0 : ∀ off, off < 16 → s.mem "vmul_7" off=t.mem "candidate_vmul_8" off) (same1 : ∀ off, off < 32 → s.mem "vbitwise_not" off=t.mem "candidate_vbitwise_not" off)
    (j : Fin rows) :
    (runOriginal31 rest rows s).val.mem "vmul_8" j.val =
      (runCandidate31 rest rows t).val.mem "candidate_vmul_9" j.val := by
  have inside := j.isLt
  simp only [runOriginal31,runCandidate31]
  rw [FP.PointwiseScratch.dense_at rows "vmul_8" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vmul_9" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values31

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
