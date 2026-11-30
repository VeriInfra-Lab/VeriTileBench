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

def widthOriginal22 (rows : Nat) : ComputeKernel :=
  let vsum_2_ptr : RegionName := "vsum_2"
  let vsum_4_ptr : RegionName := "vsum_4"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = (tl.load($(vsum_4_ptr) + r22_z, dtype=tl.float32) * tl.toReal(tl.load($(vsum_2_ptr) + r22_z, dtype=tl.int64)))
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(vmul_1_ptr) + r22_z, r22_value)
  }

theorem widthOriginal22_exact : widthOriginal22 16=original22 := rfl

def runOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal22 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16 ≤ b "vsum_4") (lower1 : 16 ≤ b "vsum_2") (fit : rows ≤ 16) (out : rows ≤ b "vmul_1") :
    Safety.traceSafeList (model rest) b (widthOriginal22 rows).surfaceBody s := by
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_1" ∨ rows ≤ i) :
    (runOriginal22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal22]
  exact FP.DenseRoundtrip.dense_frame rows "vmul_1" _ _ r i outside

#axiomsClean safeOriginal22
#axiomsClean frameOriginal22

def widthCandidate22 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vsum_5_ptr : RegionName := "candidate_vsum_5"
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  triton {
    r25_z = tl.arange($(rows))
    r25_value = (tl.load($(candidate_vsum_5_ptr) + r25_z, dtype=tl.float32) * tl.toReal(tl.load($(candidate_vsum_2_ptr) + r25_z, dtype=tl.int64)))
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(candidate_vmul_2_ptr) + r25_z, r25_value)
  }

theorem widthCandidate22_exact : widthCandidate22 16=candidate22 := rfl

def runCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate22 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16 ≤ b "candidate_vsum_5") (lower1 : 16 ≤ b "candidate_vsum_2") (fit : rows ≤ 16) (out : rows ≤ b "candidate_vmul_2") :
    Safety.traceSafeList (model rest) b (widthCandidate22 rows).surfaceBody s := by
  simp [widthCandidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_2" ∨ rows ≤ i) :
    (runCandidate22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate22]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vmul_2" _ _ r i outside

#axiomsClean safeCandidate22
#axiomsClean frameCandidate22

theorem values22 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 16)
    (same0 : ∀ off, off < 16 → s.mem "vsum_4" off=t.mem "candidate_vsum_5" off) (same1 : ∀ off, off < 16 → s.mem "vsum_2" off=t.mem "candidate_vsum_2" off)
    (j : Fin rows) :
    (runOriginal22 rest rows s).val.mem "vmul_1" j.val =
      (runCandidate22 rest rows t).val.mem "candidate_vmul_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal22,runCandidate22]
  rw [FP.PointwiseScratch.dense_at rows "vmul_1" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vmul_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values22

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
