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

def widthOriginal16 (rows : Nat) : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vbitwise_not_ptr : RegionName := "vbitwise_not"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = (tl.load($(vdiv_ptr) + ((((r16_z / $(16)) % $(32)) * $(16)) + (r16_z % $(16))), dtype=tl.float32) * tl.where(tl.load($(vbitwise_not_ptr) + ((r16_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(vmul_ptr) + r16_z, r16_value)
  }

theorem widthOriginal16_exact : widthOriginal16 512=original16 := rfl

def runOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "vdiv") (lower1 : 32 ≤ b "vbitwise_not") (fit : rows ≤ 512) (out : rows ≤ b "vmul") :
    Safety.traceSafeList (model rest) b (widthOriginal16 rows).surfaceBody s := by
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul" ∨ rows ≤ i) :
    (runOriginal16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal16]
  exact FP.DenseRoundtrip.dense_frame rows "vmul" _ _ r i outside

#axiomsClean safeOriginal16
#axiomsClean frameOriginal16

def widthCandidate16 (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vbitwise_not_ptr : RegionName := "candidate_vbitwise_not"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = (tl.load($(candidate_vdiv_ptr) + ((((r16_z / $(16)) % $(32)) * $(16)) + (r16_z % $(16))), dtype=tl.float32) * tl.where(tl.load($(candidate_vbitwise_not_ptr) + ((r16_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(candidate_vmul_1_ptr) + r16_z, r16_value)
  }

theorem widthCandidate16_exact : widthCandidate16 512=candidate16 := rfl

def runCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "candidate_vdiv") (lower1 : 32 ≤ b "candidate_vbitwise_not") (fit : rows ≤ 512) (out : rows ≤ b "candidate_vmul_1") :
    Safety.traceSafeList (model rest) b (widthCandidate16 rows).surfaceBody s := by
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_1" ∨ rows ≤ i) :
    (runCandidate16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate16]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vmul_1" _ _ r i outside

#axiomsClean safeCandidate16
#axiomsClean frameCandidate16

theorem values16 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 512)
    (same0 : ∀ off, off < 512 → s.mem "vdiv" off=t.mem "candidate_vdiv" off) (same1 : ∀ off, off < 32 → s.mem "vbitwise_not" off=t.mem "candidate_vbitwise_not" off)
    (j : Fin rows) :
    (runOriginal16 rest rows s).val.mem "vmul" j.val =
      (runCandidate16 rest rows t).val.mem "candidate_vmul_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal16,runCandidate16]
  rw [FP.PointwiseScratch.dense_at rows "vmul" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vmul_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values16

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
