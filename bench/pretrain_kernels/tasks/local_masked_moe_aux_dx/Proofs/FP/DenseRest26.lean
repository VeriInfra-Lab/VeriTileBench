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

def widthOriginal26 (rows : Nat) : ComputeKernel :=
  let vmul_3_ptr : RegionName := "vmul_3"
  let vreciprocal_ptr : RegionName := "vreciprocal"
  triton {
    r26_z = tl.arange($(rows))
    r26_value = 1.0 / tl.toReal(tl.load($(vmul_3_ptr) + $(0), dtype=tl.int64))
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(rows)])
    tl.store($(vreciprocal_ptr) + r26_z, r26_value)
  }

theorem widthOriginal26_exact : widthOriginal26 1=original26 := rfl

def runOriginal26 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal26 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal26 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "vmul_3") (fit : rows ≤ 1) (out : rows ≤ b "vreciprocal") :
    Safety.traceSafeList (model rest) b (widthOriginal26 rows).surfaceBody s := by
  simp [widthOriginal26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal26 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vreciprocal" ∨ rows ≤ i) :
    (runOriginal26 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal26]
  exact FP.DenseRoundtrip.dense_frame rows "vreciprocal" _ _ r i outside

#axiomsClean safeOriginal26
#axiomsClean frameOriginal26

def widthCandidate26 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  let candidate_vreciprocal_ptr : RegionName := "candidate_vreciprocal"
  triton {
    r29_z = tl.arange($(rows))
    r29_value = 1.0 / tl.toReal(tl.load($(candidate_vmul_4_ptr) + $(0), dtype=tl.int64))
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(rows)])
    tl.store($(candidate_vreciprocal_ptr) + r29_z, r29_value)
  }

theorem widthCandidate26_exact : widthCandidate26 1=candidate26 := rfl

def runCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate26 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "candidate_vmul_4") (fit : rows ≤ 1) (out : rows ≤ b "candidate_vreciprocal") :
    Safety.traceSafeList (model rest) b (widthCandidate26 rows).surfaceBody s := by
  simp [widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vreciprocal" ∨ rows ≤ i) :
    (runCandidate26 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate26]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vreciprocal" _ _ r i outside

#axiomsClean safeCandidate26
#axiomsClean frameCandidate26

theorem values26 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 1)
    (same0 : ∀ off, off < 1 → s.mem "vmul_3" off=t.mem "candidate_vmul_4" off)
    (j : Fin rows) :
    (runOriginal26 rest rows s).val.mem "vreciprocal" j.val =
      (runCandidate26 rest rows t).val.mem "candidate_vreciprocal" j.val := by
  have inside := j.isLt
  simp only [runOriginal26,runCandidate26]
  rw [FP.PointwiseScratch.dense_at rows "vreciprocal" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vreciprocal" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values26

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
