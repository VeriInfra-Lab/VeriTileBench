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

def widthOriginal30 (rows : Nat) : ComputeKernel :=
  let vsum_2_ptr : RegionName := "vsum_2"
  let vmul_6_ptr : RegionName := "vmul_6"
  let vmul_7_ptr : RegionName := "vmul_7"
  triton {
    r30_z = tl.arange($(rows))
    r30_value = (tl.load($(vmul_6_ptr) + $(0), dtype=tl.float32) * tl.toReal(tl.load($(vsum_2_ptr) + r30_z, dtype=tl.int64)))
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(vmul_7_ptr) + r30_z, r30_value)
  }

theorem widthOriginal30_exact : widthOriginal30 16=original30 := rfl

def runOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal30 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "vmul_6") (lower1 : 16 ≤ b "vsum_2") (fit : rows ≤ 16) (out : rows ≤ b "vmul_7") :
    Safety.traceSafeList (model rest) b (widthOriginal30 rows).surfaceBody s := by
  simp [widthOriginal30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_7" ∨ rows ≤ i) :
    (runOriginal30 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal30]
  exact FP.DenseRoundtrip.dense_frame rows "vmul_7" _ _ r i outside

#axiomsClean safeOriginal30
#axiomsClean frameOriginal30

def widthCandidate30 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  triton {
    r33_z = tl.arange($(rows))
    r33_value = (tl.load($(candidate_vmul_7_ptr) + $(0), dtype=tl.float32) * tl.toReal(tl.load($(candidate_vsum_2_ptr) + r33_z, dtype=tl.int64)))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(rows)])
    tl.store($(candidate_vmul_8_ptr) + r33_z, r33_value)
  }

theorem widthCandidate30_exact : widthCandidate30 16=candidate30 := rfl

def runCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate30 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "candidate_vmul_7") (lower1 : 16 ≤ b "candidate_vsum_2") (fit : rows ≤ 16) (out : rows ≤ b "candidate_vmul_8") :
    Safety.traceSafeList (model rest) b (widthCandidate30 rows).surfaceBody s := by
  simp [widthCandidate30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_8" ∨ rows ≤ i) :
    (runCandidate30 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate30]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vmul_8" _ _ r i outside

#axiomsClean safeCandidate30
#axiomsClean frameCandidate30

theorem values30 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 16)
    (same0 : ∀ off, off < 1 → s.mem "vmul_6" off=t.mem "candidate_vmul_7" off) (same1 : ∀ off, off < 16 → s.mem "vsum_2" off=t.mem "candidate_vsum_2" off)
    (j : Fin rows) :
    (runOriginal30 rest rows s).val.mem "vmul_7" j.val =
      (runCandidate30 rest rows t).val.mem "candidate_vmul_8" j.val := by
  have inside := j.isLt
  simp only [runOriginal30,runCandidate30]
  rw [FP.PointwiseScratch.dense_at rows "vmul_7" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vmul_8" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values30

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
