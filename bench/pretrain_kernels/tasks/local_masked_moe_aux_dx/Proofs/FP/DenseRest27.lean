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

def widthOriginal27 (rows : Nat) : ComputeKernel :=
  let vreciprocal_ptr : RegionName := "vreciprocal"
  let vmul_4_ptr : RegionName := "vmul_4"
  triton {
    r27_z = tl.arange($(rows))
    r27_value = (tl.load($(vreciprocal_ptr) + $(0), dtype=tl.float32) * 2.08)
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(rows)])
    tl.store($(vmul_4_ptr) + r27_z, r27_value)
  }

theorem widthOriginal27_exact : widthOriginal27 1=original27 := rfl

def runOriginal27 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal27 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal27 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "vreciprocal") (fit : rows ≤ 1) (out : rows ≤ b "vmul_4") :
    Safety.traceSafeList (model rest) b (widthOriginal27 rows).surfaceBody s := by
  simp [widthOriginal27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal27 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_4" ∨ rows ≤ i) :
    (runOriginal27 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal27]
  exact FP.DenseRoundtrip.dense_frame rows "vmul_4" _ _ r i outside

#axiomsClean safeOriginal27
#axiomsClean frameOriginal27

def widthCandidate27 (rows : Nat) : ComputeKernel :=
  let candidate_vreciprocal_ptr : RegionName := "candidate_vreciprocal"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  triton {
    r30_z = tl.arange($(rows))
    r30_value = (tl.load($(candidate_vreciprocal_ptr) + $(0), dtype=tl.float32) * 2.08)
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(candidate_vmul_5_ptr) + r30_z, r30_value)
  }

theorem widthCandidate27_exact : widthCandidate27 1=candidate27 := rfl

def runCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate27 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "candidate_vreciprocal") (fit : rows ≤ 1) (out : rows ≤ b "candidate_vmul_5") :
    Safety.traceSafeList (model rest) b (widthCandidate27 rows).surfaceBody s := by
  simp [widthCandidate27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_5" ∨ rows ≤ i) :
    (runCandidate27 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate27]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vmul_5" _ _ r i outside

#axiomsClean safeCandidate27
#axiomsClean frameCandidate27

theorem values27 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 1)
    (same0 : ∀ off, off < 1 → s.mem "vreciprocal" off=t.mem "candidate_vreciprocal" off)
    (j : Fin rows) :
    (runOriginal27 rest rows s).val.mem "vmul_4" j.val =
      (runCandidate27 rest rows t).val.mem "candidate_vmul_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal27,runCandidate27]
  rw [FP.PointwiseScratch.dense_at rows "vmul_4" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vmul_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values27

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
