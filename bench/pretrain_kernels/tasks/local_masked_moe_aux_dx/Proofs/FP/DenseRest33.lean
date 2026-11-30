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

def widthOriginal33 (rows : Nat) : ComputeKernel :=
  let vadd_ptr : RegionName := "vadd"
  let vdiv_1_ptr : RegionName := "vdiv_1"
  let vdiv_2_ptr : RegionName := "vdiv_2"
  triton {
    r33_z = tl.arange($(rows))
    r33_value = (tl.load($(vdiv_1_ptr) + ((((r33_z / $(16)) % $(32)) * $(16)) + (r33_z % $(16))), dtype=tl.float32) / tl.load($(vadd_ptr) + ((r33_z / $(16)) % $(32)), dtype=tl.float32))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(rows)])
    tl.store($(vdiv_2_ptr) + r33_z, r33_value)
  }

theorem widthOriginal33_exact : widthOriginal33 512=original33 := rfl

def runOriginal33 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal33 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal33 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "vdiv_1") (lower1 : 32 ≤ b "vadd") (fit : rows ≤ 512) (out : rows ≤ b "vdiv_2") :
    Safety.traceSafeList (model rest) b (widthOriginal33 rows).surfaceBody s := by
  simp [widthOriginal33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal33 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vdiv_2" ∨ rows ≤ i) :
    (runOriginal33 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal33]
  exact FP.DenseRoundtrip.dense_frame rows "vdiv_2" _ _ r i outside

#axiomsClean safeOriginal33
#axiomsClean frameOriginal33

def widthCandidate33 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vdiv_1_ptr : RegionName := "candidate_vdiv_1"
  let candidate_vdiv_2_ptr : RegionName := "candidate_vdiv_2"
  triton {
    r36_z = tl.arange($(rows))
    r36_value = (tl.load($(candidate_vdiv_1_ptr) + ((((r36_z / $(16)) % $(32)) * $(16)) + (r36_z % $(16))), dtype=tl.float32) / tl.load($(candidate_vadd_ptr) + ((r36_z / $(16)) % $(32)), dtype=tl.float32))
    r36_value = r36_value.to(tl.float32)
    r36_value = tl.broadcast_to(r36_value, [$(rows)])
    tl.store($(candidate_vdiv_2_ptr) + r36_z, r36_value)
  }

theorem widthCandidate33_exact : widthCandidate33 512=candidate33 := rfl

def runCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate33 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "candidate_vdiv_1") (lower1 : 32 ≤ b "candidate_vadd") (fit : rows ≤ 512) (out : rows ≤ b "candidate_vdiv_2") :
    Safety.traceSafeList (model rest) b (widthCandidate33 rows).surfaceBody s := by
  simp [widthCandidate33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vdiv_2" ∨ rows ≤ i) :
    (runCandidate33 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate33]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vdiv_2" _ _ r i outside

#axiomsClean safeCandidate33
#axiomsClean frameCandidate33

theorem values33 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 512)
    (same0 : ∀ off, off < 512 → s.mem "vdiv_1" off=t.mem "candidate_vdiv_1" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off=t.mem "candidate_vadd" off)
    (j : Fin rows) :
    (runOriginal33 rest rows s).val.mem "vdiv_2" j.val =
      (runCandidate33 rest rows t).val.mem "candidate_vdiv_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal33,runCandidate33]
  rw [FP.PointwiseScratch.dense_at rows "vdiv_2" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vdiv_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values33

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
