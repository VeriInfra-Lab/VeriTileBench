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

def widthOriginal35 (rows : Nat) : ComputeKernel :=
  let vdiv_2_ptr : RegionName := "vdiv_2"
  let vneg_ptr : RegionName := "vneg"
  let vmul_9_ptr : RegionName := "vmul_9"
  triton {
    r35_z = tl.arange($(rows))
    r35_value = (tl.load($(vneg_ptr) + ((((r35_z / $(16)) % $(32)) * $(16)) + (r35_z % $(16))), dtype=tl.float32) * tl.load($(vdiv_2_ptr) + ((((r35_z / $(16)) % $(32)) * $(16)) + (r35_z % $(16))), dtype=tl.float32))
    r35_value = r35_value.to(tl.float32)
    r35_value = tl.broadcast_to(r35_value, [$(rows)])
    tl.store($(vmul_9_ptr) + r35_z, r35_value)
  }

theorem widthOriginal35_exact : widthOriginal35 512=original35 := rfl

def runOriginal35 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal35 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal35 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "vneg") (lower1 : 512 ≤ b "vdiv_2") (fit : rows ≤ 512) (out : rows ≤ b "vmul_9") :
    Safety.traceSafeList (model rest) b (widthOriginal35 rows).surfaceBody s := by
  simp [widthOriginal35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal35 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_9" ∨ rows ≤ i) :
    (runOriginal35 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal35]
  exact FP.DenseRoundtrip.dense_frame rows "vmul_9" _ _ r i outside

#axiomsClean safeOriginal35
#axiomsClean frameOriginal35

def widthCandidate35 (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_2_ptr : RegionName := "candidate_vdiv_2"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  triton {
    r38_z = tl.arange($(rows))
    r38_value = (tl.load($(candidate_vneg_ptr) + ((((r38_z / $(16)) % $(32)) * $(16)) + (r38_z % $(16))), dtype=tl.float32) * tl.load($(candidate_vdiv_2_ptr) + ((((r38_z / $(16)) % $(32)) * $(16)) + (r38_z % $(16))), dtype=tl.float32))
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(rows)])
    tl.store($(candidate_vmul_10_ptr) + r38_z, r38_value)
  }

theorem widthCandidate35_exact : widthCandidate35 512=candidate35 := rfl

def runCandidate35 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate35 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate35 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512 ≤ b "candidate_vneg") (lower1 : 512 ≤ b "candidate_vdiv_2") (fit : rows ≤ 512) (out : rows ≤ b "candidate_vmul_10") :
    Safety.traceSafeList (model rest) b (widthCandidate35 rows).surfaceBody s := by
  simp [widthCandidate35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate35 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_10" ∨ rows ≤ i) :
    (runCandidate35 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate35]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_vmul_10" _ _ r i outside

#axiomsClean safeCandidate35
#axiomsClean frameCandidate35

theorem values35 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows ≤ 512)
    (same0 : ∀ off, off < 512 → s.mem "vneg" off=t.mem "candidate_vneg" off) (same1 : ∀ off, off < 512 → s.mem "vdiv_2" off=t.mem "candidate_vdiv_2" off)
    (j : Fin rows) :
    (runOriginal35 rest rows s).val.mem "vmul_9" j.val =
      (runCandidate35 rest rows t).val.mem "candidate_vmul_10" j.val := by
  have inside := j.isLt
  simp only [runOriginal35,runCandidate35]
  rw [FP.PointwiseScratch.dense_at rows "vmul_9" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_vmul_10" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values35

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
