import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix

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

def widthOriginal7 (rows : Nat) : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let visnan_ptr : RegionName := "visnan"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = (tl.load($(vdiv_ptr) + ((((r7_z / $(16)) % $(32)) * $(16)) + (r7_z % $(16))), dtype=tl.float32) != tl.load($(vdiv_ptr) + ((((r7_z / $(16)) % $(32)) * $(16)) + (r7_z % $(16))), dtype=tl.float32))
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(visnan_ptr) + r7_z, r7_value)
  }

theorem widthOriginal7_exact : widthOriginal7 512=original7 := rfl

def runOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512≤b "vdiv") (fit : rows≤512) (out : rows≤b "visnan") :
    Safety.traceSafeList (model rest) b (widthOriginal7 rows).surfaceBody s := by
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"visnan" ∨ rows ≤ i) :
    (runOriginal7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal7]
  exact FP.DenseRoundtrip.dense_frame rows "visnan" _ _ r i outside

#axiomsClean safeOriginal7
#axiomsClean frameOriginal7

def widthCandidate7 (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_visnan_ptr : RegionName := "candidate_visnan"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = (tl.load($(candidate_vdiv_ptr) + ((((r7_z / $(16)) % $(32)) * $(16)) + (r7_z % $(16))), dtype=tl.float32) != tl.load($(candidate_vdiv_ptr) + ((((r7_z / $(16)) % $(32)) * $(16)) + (r7_z % $(16))), dtype=tl.float32))
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(candidate_visnan_ptr) + r7_z, r7_value)
  }

theorem widthCandidate7_exact : widthCandidate7 512=candidate7 := rfl

def runCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,comparison_ready]
  rfl

theorem safeCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512≤b "candidate_vdiv") (fit : rows≤512) (out : rows≤b "candidate_visnan") :
    Safety.traceSafeList (model rest) b (widthCandidate7 rows).surfaceBody s := by
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_visnan" ∨ rows ≤ i) :
    (runCandidate7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate7]
  exact FP.DenseRoundtrip.dense_frame rows "candidate_visnan" _ _ r i outside

#axiomsClean safeCandidate7
#axiomsClean frameCandidate7

theorem values7 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤512)
    (same0 : ∀ off, off<512 → s.mem "vdiv" off=t.mem "candidate_vdiv" off)
    (j : Fin rows) :
    (runOriginal7 rest rows s).val.mem "visnan" j.val =
      (runCandidate7 rest rows t).val.mem "candidate_visnan" j.val := by
  have inside := j.isLt
  simp only [runOriginal7,runCandidate7]
  rw [FP.PointwiseScratch.dense_at rows "visnan" _ _ _ inside,
      FP.PointwiseScratch.dense_at rows "candidate_visnan" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values7

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
