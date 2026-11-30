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

def widthOriginal36 (rows : Nat) : ComputeKernel :=
  let vadd_ptr : RegionName := "vadd"
  let vmul_8_ptr : RegionName := "vmul_8"
  let vdiv_3_ptr : RegionName := "vdiv_3"
  triton {
    r36_z = tl.arange($(rows))
    r36_value = (tl.load($(vmul_8_ptr) + ((((r36_z / $(16)) % $(32)) * $(16)) + (r36_z % $(16))), dtype=tl.float32) / tl.load($(vadd_ptr) + ((r36_z / $(16)) % $(32)), dtype=tl.float32))
    r36_value = r36_value.to(tl.float32)
    r36_value = tl.broadcast_to(r36_value, [$(rows)])
    tl.store($(vdiv_3_ptr) + r36_z, r36_value)
  }

theorem widthOriginal36_exact : widthOriginal36 512=original36 := rfl

def runOriginal36 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal36 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal36 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "vmul_8") (lower1 : 32 ≤ b "vadd") (fit : rows ≤ 512) (out : rows ≤ b "vdiv_3") :
    Safety.traceSafeList (model rest) b (widthOriginal36 rows).surfaceBody s := by
  simp [widthOriginal36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal36 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vdiv_3" ∨ rows ≤ i) :
    (runOriginal36 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal36]
  exact FP.DenseRoundtrip.dense_frame rows "vdiv_3" _ _ r i outside

#axiomsClean safeOriginal36
#axiomsClean frameOriginal36

def widthCandidate36 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  let candidate_vdiv_3_ptr : RegionName := "candidate_vdiv_3"
  triton {
    r39_z = tl.arange($(rows))
    r39_value = (tl.load($(candidate_vmul_9_ptr) + ((((r39_z / $(16)) % $(32)) * $(16)) + (r39_z % $(16))), dtype=tl.float32) / tl.load($(candidate_vadd_ptr) + ((r39_z / $(16)) % $(32)), dtype=tl.float32))
    r39_value = r39_value.to(tl.float32)
    r39_value = tl.broadcast_to(r39_value, [$(rows)])
    tl.store($(candidate_vdiv_3_ptr) + r39_z, r39_value)
  }

theorem widthCandidate36_exact : widthCandidate36 512=candidate36 := rfl

def runCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate36 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "candidate_vmul_9") (lower1 : 32 ≤ b "candidate_vadd") (fit : rows ≤ 512) (out : rows ≤ b "candidate_vdiv_3") :
    Safety.traceSafeList (model rest) b (widthCandidate36 rows).surfaceBody s := by
  simp [widthCandidate36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vdiv_3" ∨ rows ≤ i) :
    (runCandidate36 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate36]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vdiv_3" _ _ r i outside

#axiomsClean safeCandidate36
#axiomsClean frameCandidate36

theorem values36 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 512)
    (same0 : ∀ off, off < 512 → s.mem "vmul_8" off=t.mem "candidate_vmul_9" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off=t.mem "candidate_vadd" off)
    (j : Fin rows) :
    (runOriginal36 rest rows s).val.mem "vdiv_3" j.val =
      (runCandidate36 rest rows t).val.mem "candidate_vdiv_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal36,runCandidate36]
  rw [FP.PointwiseScratch.dense_at rows "vdiv_3" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vdiv_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values36

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
