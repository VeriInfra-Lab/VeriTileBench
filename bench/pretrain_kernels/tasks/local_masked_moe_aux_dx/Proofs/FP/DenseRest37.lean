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

def widthOriginal37 (rows : Nat) : ComputeKernel :=
  let vmul_9_ptr : RegionName := "vmul_9"
  let vsum_6_ptr : RegionName := "vsum_6"
  triton {
    r37_z = tl.arange($(rows))
    r37_lane = tl.arange($(16))
    r37_value = tl.sum(tl.load($(vmul_9_ptr) + ((r37_z[:, None] * $(16)) + r37_lane[None, :]), dtype=tl.float32), axis=1)
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(rows)])
    tl.store($(vsum_6_ptr) + r37_z, r37_value)
  }

theorem widthOriginal37_exact : widthOriginal37 32=original37 := rfl

def runOriginal37 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal37 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal37 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "vmul_9") (fit : rows ≤ 32) (out : rows ≤ b "vsum_6") :
    Safety.traceSafeList (model rest) b (widthOriginal37 rows).surfaceBody s := by
  simp [widthOriginal37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal37 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsum_6" ∨ rows ≤ i) :
    (runOriginal37 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal37]
  exact FP.DenseRoundtrip.dense_frame rows "vsum_6" _ _ r i outside

#axiomsClean safeOriginal37
#axiomsClean frameOriginal37

def widthCandidate37 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  let candidate_vsum_7_ptr : RegionName := "candidate_vsum_7"
  triton {
    r40_z = tl.arange($(rows))
    r40_lane = tl.arange($(16))
    r40_value = tl.sum(tl.load($(candidate_vmul_10_ptr) + ((r40_z[:, None] * $(16)) + r40_lane[None, :]), dtype=tl.float32), axis=1)
    r40_value = r40_value.to(tl.float32)
    r40_value = tl.broadcast_to(r40_value, [$(rows)])
    tl.store($(candidate_vsum_7_ptr) + r40_z, r40_value)
  }

theorem widthCandidate37_exact : widthCandidate37 32=candidate37 := rfl

def runCandidate37 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate37 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate37 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "candidate_vmul_10") (fit : rows ≤ 32) (out : rows ≤ b "candidate_vsum_7") :
    Safety.traceSafeList (model rest) b (widthCandidate37 rows).surfaceBody s := by
  simp [widthCandidate37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate37 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_7" ∨ rows ≤ i) :
    (runCandidate37 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate37]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vsum_7" _ _ r i outside

#axiomsClean safeCandidate37
#axiomsClean frameCandidate37

theorem values37 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 32)
    (same0 : ∀ off, off < 512 → s.mem "vmul_9" off=t.mem "candidate_vmul_10" off)
    (j : Fin rows) :
    (runOriginal37 rest rows s).val.mem "vsum_6" j.val =
      (runCandidate37 rest rows t).val.mem "candidate_vsum_7" j.val := by
  have inside := j.isLt
  simp only [runOriginal37,runCandidate37]
  rw [FP.PointwiseScratch.dense_at rows "vsum_6" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vsum_7" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values37

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
