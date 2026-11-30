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

def widthOriginal25 (rows : Nat) : ComputeKernel :=
  let vclamp_min_ptr : RegionName := "vclamp_min"
  let vmul_2_ptr : RegionName := "vmul_2"
  let vmul_3_ptr : RegionName := "vmul_3"
  triton {
    r25_z = tl.arange($(rows))
    r25_value = (tl.load($(vmul_2_ptr) + $(0), dtype=tl.int64) * tl.load($(vclamp_min_ptr) + $(0), dtype=tl.int64))
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(vmul_3_ptr) + r25_z, r25_value)
  }

theorem widthOriginal25_exact : widthOriginal25 1=original25 := rfl

def runOriginal25 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal25 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal25 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "vmul_2") (lower1 : 1 ≤ b "vclamp_min") (fit : rows ≤ 1) (out : rows ≤ b "vmul_3") :
    Safety.traceSafeList (model rest) b (widthOriginal25 rows).surfaceBody s := by
  simp [widthOriginal25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal25 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_3" ∨ rows ≤ i) :
    (runOriginal25 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal25]
  exact FP.DenseRoundtrip.dense_frame rows "vmul_3" _ _ r i outside

#axiomsClean safeOriginal25
#axiomsClean frameOriginal25

def widthCandidate25 (rows : Nat) : ComputeKernel :=
  let candidate_vclamp_min_1_ptr : RegionName := "candidate_vclamp_min_1"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  triton {
    r28_z = tl.arange($(rows))
    r28_value = (tl.load($(candidate_vmul_3_ptr) + $(0), dtype=tl.int64) * tl.load($(candidate_vclamp_min_1_ptr) + $(0), dtype=tl.int64))
    r28_value = tl.broadcast_to(r28_value, [$(rows)])
    tl.store($(candidate_vmul_4_ptr) + r28_z, r28_value)
  }

theorem widthCandidate25_exact : widthCandidate25 1=candidate25 := rfl

def runCandidate25 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate25 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate25 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1 ≤ b "candidate_vmul_3") (lower1 : 1 ≤ b "candidate_vclamp_min_1") (fit : rows ≤ 1) (out : rows ≤ b "candidate_vmul_4") :
    Safety.traceSafeList (model rest) b (widthCandidate25 rows).surfaceBody s := by
  simp [widthCandidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate25 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_4" ∨ rows ≤ i) :
    (runCandidate25 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate25]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vmul_4" _ _ r i outside

#axiomsClean safeCandidate25
#axiomsClean frameCandidate25

theorem values25 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 1)
    (same0 : ∀ off, off < 1 → s.mem "vmul_2" off=t.mem "candidate_vmul_3" off) (same1 : ∀ off, off < 1 → s.mem "vclamp_min" off=t.mem "candidate_vclamp_min_1" off)
    (j : Fin rows) :
    (runOriginal25 rest rows s).val.mem "vmul_3" j.val =
      (runCandidate25 rest rows t).val.mem "candidate_vmul_4" j.val := by
  have inside := j.isLt
  simp only [runOriginal25,runCandidate25]
  rw [FP.PointwiseScratch.dense_at rows "vmul_3" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vmul_4" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values25

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
