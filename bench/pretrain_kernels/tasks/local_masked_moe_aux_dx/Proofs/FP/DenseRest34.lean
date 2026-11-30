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

def widthOriginal34 (rows : Nat) : ComputeKernel :=
  let vmul_8_ptr : RegionName := "vmul_8"
  let vneg_ptr : RegionName := "vneg"
  triton {
    r34_z = tl.arange($(rows))
    r34_value = -tl.load($(vmul_8_ptr) + ((((r34_z / $(16)) % $(32)) * $(16)) + (r34_z % $(16))), dtype=tl.float32)
    r34_value = r34_value.to(tl.float32)
    r34_value = tl.broadcast_to(r34_value, [$(rows)])
    tl.store($(vneg_ptr) + r34_z, r34_value)
  }

theorem widthOriginal34_exact : widthOriginal34 512=original34 := rfl

def runOriginal34 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal34 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal34 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "vmul_8") (fit : rows ≤ 512) (out : rows ≤ b "vneg") :
    Safety.traceSafeList (model rest) b (widthOriginal34 rows).surfaceBody s := by
  simp [widthOriginal34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal34 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vneg" ∨ rows ≤ i) :
    (runOriginal34 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal34]
  exact FP.DenseRoundtrip.dense_frame rows "vneg" _ _ r i outside

#axiomsClean safeOriginal34
#axiomsClean frameOriginal34

def widthCandidate34 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  triton {
    r37_z = tl.arange($(rows))
    r37_value = -tl.load($(candidate_vmul_9_ptr) + ((((r37_z / $(16)) % $(32)) * $(16)) + (r37_z % $(16))), dtype=tl.float32)
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(rows)])
    tl.store($(candidate_vneg_ptr) + r37_z, r37_value)
  }

theorem widthCandidate34_exact : widthCandidate34 512=candidate34 := rfl

def runCandidate34 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate34 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate34 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "candidate_vmul_9") (fit : rows ≤ 512) (out : rows ≤ b "candidate_vneg") :
    Safety.traceSafeList (model rest) b (widthCandidate34 rows).surfaceBody s := by
  simp [widthCandidate34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate34 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vneg" ∨ rows ≤ i) :
    (runCandidate34 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate34]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vneg" _ _ r i outside

#axiomsClean safeCandidate34
#axiomsClean frameCandidate34

theorem values34 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 512)
    (same0 : ∀ off, off < 512 → s.mem "vmul_8" off=t.mem "candidate_vmul_9" off)
    (j : Fin rows) :
    (runOriginal34 rest rows s).val.mem "vneg" j.val =
      (runCandidate34 rest rows t).val.mem "candidate_vneg" j.val := by
  have inside := j.isLt
  simp only [runOriginal34,runCandidate34]
  rw [FP.PointwiseScratch.dense_at rows "vneg" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vneg" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values34

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
