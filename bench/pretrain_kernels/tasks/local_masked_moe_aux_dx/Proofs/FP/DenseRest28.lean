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

def widthOriginal28 (rows : Nat) : ComputeKernel :=
  let vsum_5_ptr : RegionName := "vsum_5"
  let vmul_4_ptr : RegionName := "vmul_4"
  let vmul_5_ptr : RegionName := "vmul_5"
  triton {
    r28_z = tl.arange($(rows))
    r28_value = (tl.load($(vsum_5_ptr) + $(0), dtype=tl.float32) * tl.load($(vmul_4_ptr) + $(0), dtype=tl.float32))
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(rows)])
    tl.store($(vmul_5_ptr) + r28_z, r28_value)
  }

theorem widthOriginal28_exact : widthOriginal28 1=original28 := rfl

def runOriginal28 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal28 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal28 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "vsum_5") (lower1 : 1 ≤ b "vmul_4") (fit : rows ≤ 1) (out : rows ≤ b "vmul_5") :
    Safety.traceSafeList (model rest) b (widthOriginal28 rows).surfaceBody s := by
  simp [widthOriginal28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal28 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_5" ∨ rows ≤ i) :
    (runOriginal28 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal28]
  exact FP.DenseRoundtrip.dense_frame rows "vmul_5" _ _ r i outside

#axiomsClean safeOriginal28
#axiomsClean frameOriginal28

def widthCandidate28 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_6_ptr : RegionName := "candidate_vsum_6"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  triton {
    r31_z = tl.arange($(rows))
    r31_value = (tl.load($(candidate_vsum_6_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vmul_5_ptr) + $(0), dtype=tl.float32))
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(rows)])
    tl.store($(candidate_vmul_6_ptr) + r31_z, r31_value)
  }

theorem widthCandidate28_exact : widthCandidate28 1=candidate28 := rfl

def runCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate28 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "candidate_vsum_6") (lower1 : 1 ≤ b "candidate_vmul_5") (fit : rows ≤ 1) (out : rows ≤ b "candidate_vmul_6") :
    Safety.traceSafeList (model rest) b (widthCandidate28 rows).surfaceBody s := by
  simp [widthCandidate28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_6" ∨ rows ≤ i) :
    (runCandidate28 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate28]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vmul_6" _ _ r i outside

#axiomsClean safeCandidate28
#axiomsClean frameCandidate28

theorem values28 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 1)
    (same0 : ∀ off, off < 1 → s.mem "vsum_5" off=t.mem "candidate_vsum_6" off) (same1 : ∀ off, off < 1 → s.mem "vmul_4" off=t.mem "candidate_vmul_5" off)
    (j : Fin rows) :
    (runOriginal28 rest rows s).val.mem "vmul_5" j.val =
      (runCandidate28 rest rows t).val.mem "candidate_vmul_6" j.val := by
  have inside := j.isLt
  simp only [runOriginal28,runCandidate28]
  rw [FP.PointwiseScratch.dense_at rows "vmul_5" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vmul_6" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values28

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
