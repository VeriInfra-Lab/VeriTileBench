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

def widthOriginal24 (rows : Nat) : ComputeKernel :=
  let vclamp_min_ptr : RegionName := "vclamp_min"
  let vmul_2_ptr : RegionName := "vmul_2"
  triton {
    r24_z = tl.arange($(rows))
    r24_value = (tl.load($(vclamp_min_ptr) + $(0), dtype=tl.int64) * tl.full([], $(2), dtype=tl.int64))
    r24_value = tl.broadcast_to(r24_value, [$(rows)])
    tl.store($(vmul_2_ptr) + r24_z, r24_value)
  }

theorem widthOriginal24_exact : widthOriginal24 1=original24 := rfl

def runOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal24 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "vclamp_min") (fit : rows ≤ 1) (out : rows ≤ b "vmul_2") :
    Safety.traceSafeList (model rest) b (widthOriginal24 rows).surfaceBody s := by
  simp [widthOriginal24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_2" ∨ rows ≤ i) :
    (runOriginal24 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal24]
  exact FP.DenseRoundtrip.dense_frame rows "vmul_2" _ _ r i outside

#axiomsClean safeOriginal24
#axiomsClean frameOriginal24

def widthCandidate24 (rows : Nat) : ComputeKernel :=
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  triton {
    r27_z = tl.arange($(rows))
    r27_value = (tl.load($(candidate_vclamp_min_ptr) + $(0), dtype=tl.int64) * tl.full([], $(2), dtype=tl.int64))
    r27_value = tl.broadcast_to(r27_value, [$(rows)])
    tl.store($(candidate_vmul_3_ptr) + r27_z, r27_value)
  }

theorem widthCandidate24_exact : widthCandidate24 1=candidate24 := rfl

def runCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate24 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "candidate_vclamp_min") (fit : rows ≤ 1) (out : rows ≤ b "candidate_vmul_3") :
    Safety.traceSafeList (model rest) b (widthCandidate24 rows).surfaceBody s := by
  simp [widthCandidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_3" ∨ rows ≤ i) :
    (runCandidate24 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate24]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vmul_3" _ _ r i outside

#axiomsClean safeCandidate24
#axiomsClean frameCandidate24

theorem values24 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 1)
    (same0 : ∀ off, off < 1 → s.mem "vclamp_min" off=t.mem "candidate_vclamp_min" off)
    (j : Fin rows) :
    (runOriginal24 rest rows s).val.mem "vmul_2" j.val =
      (runCandidate24 rest rows t).val.mem "candidate_vmul_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal24,runCandidate24]
  rw [FP.PointwiseScratch.dense_at rows "vmul_2" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vmul_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values24

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
