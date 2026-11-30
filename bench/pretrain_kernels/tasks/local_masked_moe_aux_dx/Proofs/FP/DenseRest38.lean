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

def widthOriginal38 (rows : Nat) : ComputeKernel :=
  let vdiv_3_ptr : RegionName := "vdiv_3"
  let vsum_6_ptr : RegionName := "vsum_6"
  let vadd_1_ptr : RegionName := "vadd_1"
  triton {
    r38_z = tl.arange($(rows))
    r38_value = (tl.load($(vdiv_3_ptr) + ((((r38_z / $(16)) % $(32)) * $(16)) + (r38_z % $(16))), dtype=tl.float32) + tl.load($(vsum_6_ptr) + ((r38_z / $(16)) % $(32)), dtype=tl.float32))
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(rows)])
    tl.store($(vadd_1_ptr) + r38_z, r38_value)
  }

theorem widthOriginal38_exact : widthOriginal38 512=original38 := rfl

def runOriginal38 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal38 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal38 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "vdiv_3") (lower1 : 32 ≤ b "vsum_6") (fit : rows ≤ 512) (out : rows ≤ b "vadd_1") :
    Safety.traceSafeList (model rest) b (widthOriginal38 rows).surfaceBody s := by
  simp [widthOriginal38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal38 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_1" ∨ rows ≤ i) :
    (runOriginal38 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal38]
  exact FP.DenseRoundtrip.dense_frame rows "vadd_1" _ _ r i outside

#axiomsClean safeOriginal38
#axiomsClean frameOriginal38

def widthCandidate38 (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_3_ptr : RegionName := "candidate_vdiv_3"
  let candidate_vsum_7_ptr : RegionName := "candidate_vsum_7"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  triton {
    r41_z = tl.arange($(rows))
    r41_value = (tl.load($(candidate_vdiv_3_ptr) + ((((r41_z / $(16)) % $(32)) * $(16)) + (r41_z % $(16))), dtype=tl.float32) + tl.load($(candidate_vsum_7_ptr) + ((r41_z / $(16)) % $(32)), dtype=tl.float32))
    r41_value = r41_value.to(tl.float32)
    r41_value = tl.broadcast_to(r41_value, [$(rows)])
    tl.store($(candidate_vadd_1_ptr) + r41_z, r41_value)
  }

theorem widthCandidate38_exact : widthCandidate38 512=candidate38 := rfl

def runCandidate38 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate38 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate38 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "candidate_vdiv_3") (lower1 : 32 ≤ b "candidate_vsum_7") (fit : rows ≤ 512) (out : rows ≤ b "candidate_vadd_1") :
    Safety.traceSafeList (model rest) b (widthCandidate38 rows).surfaceBody s := by
  simp [widthCandidate38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate38 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_1" ∨ rows ≤ i) :
    (runCandidate38 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate38]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vadd_1" _ _ r i outside

#axiomsClean safeCandidate38
#axiomsClean frameCandidate38

theorem values38 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 512)
    (same0 : ∀ off, off < 512 → s.mem "vdiv_3" off=t.mem "candidate_vdiv_3" off) (same1 : ∀ off, off < 32 → s.mem "vsum_6" off=t.mem "candidate_vsum_7" off)
    (j : Fin rows) :
    (runOriginal38 rest rows s).val.mem "vadd_1" j.val =
      (runCandidate38 rest rows t).val.mem "candidate_vadd_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal38,runCandidate38]
  rw [FP.PointwiseScratch.dense_at rows "vadd_1" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vadd_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values38

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
