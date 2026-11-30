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

def widthOriginal32 (rows : Nat) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vadd_ptr : RegionName := "vadd"
  let vdiv_1_ptr : RegionName := "vdiv_1"
  triton {
    r32_z = tl.arange($(rows))
    r32_value = (tl.load($(vsigmoid_ptr) + ((((r32_z / $(16)) % $(32)) * $(16)) + (r32_z % $(16))), dtype=tl.float32) / tl.load($(vadd_ptr) + ((r32_z / $(16)) % $(32)), dtype=tl.float32))
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(rows)])
    tl.store($(vdiv_1_ptr) + r32_z, r32_value)
  }

theorem widthOriginal32_exact : widthOriginal32 512=original32 := rfl

def runOriginal32 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal32 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal32 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "vsigmoid") (lower1 : 32 ≤ b "vadd") (fit : rows ≤ 512) (out : rows ≤ b "vdiv_1") :
    Safety.traceSafeList (model rest) b (widthOriginal32 rows).surfaceBody s := by
  simp [widthOriginal32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal32 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vdiv_1" ∨ rows ≤ i) :
    (runOriginal32 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal32]
  exact FP.DenseRoundtrip.dense_frame rows "vdiv_1" _ _ r i outside

#axiomsClean safeOriginal32
#axiomsClean frameOriginal32

def widthCandidate32 (rows : Nat) : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vdiv_1_ptr : RegionName := "candidate_vdiv_1"
  triton {
    r35_z = tl.arange($(rows))
    r35_value = (tl.load($(candidate_vsigmoid_ptr) + ((((r35_z / $(16)) % $(32)) * $(16)) + (r35_z % $(16))), dtype=tl.float32) / tl.load($(candidate_vadd_ptr) + ((r35_z / $(16)) % $(32)), dtype=tl.float32))
    r35_value = r35_value.to(tl.float32)
    r35_value = tl.broadcast_to(r35_value, [$(rows)])
    tl.store($(candidate_vdiv_1_ptr) + r35_z, r35_value)
  }

theorem widthCandidate32_exact : widthCandidate32 512=candidate32 := rfl

def runCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate32 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "candidate_vsigmoid") (lower1 : 32 ≤ b "candidate_vadd") (fit : rows ≤ 512) (out : rows ≤ b "candidate_vdiv_1") :
    Safety.traceSafeList (model rest) b (widthCandidate32 rows).surfaceBody s := by
  simp [widthCandidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vdiv_1" ∨ rows ≤ i) :
    (runCandidate32 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate32]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vdiv_1" _ _ r i outside

#axiomsClean safeCandidate32
#axiomsClean frameCandidate32

theorem values32 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 512)
    (same0 : ∀ off, off < 512 → s.mem "vsigmoid" off=t.mem "candidate_vsigmoid" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off=t.mem "candidate_vadd" off)
    (j : Fin rows) :
    (runOriginal32 rest rows s).val.mem "vdiv_1" j.val =
      (runCandidate32 rest rows t).val.mem "candidate_vdiv_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal32,runCandidate32]
  rw [FP.PointwiseScratch.dense_at rows "vdiv_1" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vdiv_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values32

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
