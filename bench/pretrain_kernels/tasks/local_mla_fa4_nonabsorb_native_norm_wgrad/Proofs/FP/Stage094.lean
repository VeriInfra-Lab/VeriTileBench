import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal94 (rows : Nat) : ComputeKernel :=
  let vto_copy_30_ptr : RegionName := "vto_copy_30"
  let vslice_backward_3_ptr : RegionName := "vslice_backward_3"
  triton {
    r94_z = tl.arange($(rows))
    r94_value = tl.where(((((r94_z / $(1536)) % $(256)) >= $(0)) & (((r94_z / $(1536)) % $(256)) < $(128)) & ((((r94_z / $(1536)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(vto_copy_30_ptr) + ((((r94_z / $(192)) % $(8)) * $(24576)) + (((((r94_z / $(1536)) % $(256)) - $(0)) % $(128)) * $(192)) + (r94_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r94_value = r94_value.to(tl.bfloat16)
    r94_value = tl.broadcast_to(r94_value, [$(rows)])
    tl.store($(vslice_backward_3_ptr) + r94_z, r94_value)
  }

theorem widthOriginal94_exact : widthOriginal94 393216=original94 := rfl

def runOriginal94 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal94 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal94 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "vto_copy_30") (fit : rows≤393216) (out : rows≤b "vslice_backward_3") :
    Safety.traceSafeList (model rest) b (widthOriginal94 rows).surfaceBody s := by
  simp [widthOriginal94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

theorem frameOriginal94 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_3" ∨ rows ≤ i) :
    (runOriginal94 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal94]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_3" _ _ r i outside

#axiomsClean safeOriginal94
#axiomsClean frameOriginal94

def widthCandidate94 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_30_ptr : RegionName := "candidate_vto_copy_30"
  let candidate_vslice_backward_3_ptr : RegionName := "candidate_vslice_backward_3"
  triton {
    r94_z = tl.arange($(rows))
    r94_value = tl.where(((((r94_z / $(1536)) % $(256)) >= $(0)) & (((r94_z / $(1536)) % $(256)) < $(128)) & ((((r94_z / $(1536)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vto_copy_30_ptr) + ((((r94_z / $(192)) % $(8)) * $(24576)) + (((((r94_z / $(1536)) % $(256)) - $(0)) % $(128)) * $(192)) + (r94_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r94_value = r94_value.to(tl.bfloat16)
    r94_value = tl.broadcast_to(r94_value, [$(rows)])
    tl.store($(candidate_vslice_backward_3_ptr) + r94_z, r94_value)
  }

theorem widthCandidate94_exact : widthCandidate94 393216=candidate94 := rfl

def runCandidate94 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate94 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate94 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "candidate_vto_copy_30") (fit : rows≤393216) (out : rows≤b "candidate_vslice_backward_3") :
    Safety.traceSafeList (model rest) b (widthCandidate94 rows).surfaceBody s := by
  simp [widthCandidate94,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

theorem frameCandidate94 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_3" ∨ rows ≤ i) :
    (runCandidate94 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate94]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_3" _ _ r i outside

#axiomsClean safeCandidate94
#axiomsClean frameCandidate94

theorem values94 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_30" off=t.mem "candidate_vto_copy_30" off)
    (j : Fin rows) :
    (runOriginal94 rest rows s).val.mem "vslice_backward_3" j.val =
      (runCandidate94 rest rows t).val.mem "candidate_vslice_backward_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal94,runCandidate94]
  rw [PointwiseScratch.dense_at rows "vslice_backward_3" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values94

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written94 : RegionPair := ⟨"vslice_backward_3","candidate_vslice_backward_3",393216⟩

attribute [local irreducible] runOriginal94 runCandidate94 in
theorem pairedAt94 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vto_copy_30 : 196608 ≤ limits "vto_copy_30") (cap_candidate_vto_copy_30 : 196608 ≤ limits "candidate_vto_copy_30") (cap_vslice_backward_3 : 393216 ≤ limits "vslice_backward_3") (cap_candidate_vslice_backward_3 : 393216 ≤ limits "candidate_vslice_backward_3") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_30" off = t.mem "candidate_vto_copy_30" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal94 rows).surfaceBody (widthCandidate94 rows).surfaceBody
      ⟨"vslice_backward_3","candidate_vslice_backward_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal94 rest rows s limits cap_vto_copy_30 fit (fit.trans cap_vslice_backward_3)
  have rightSafe := safeCandidate94 rest rows t limits cap_candidate_vto_copy_30 fit (fit.trans cap_candidate_vslice_backward_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal94 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate94 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_3" i=b.mem "candidate_vslice_backward_3" i
    rw [ha,hb]
    exact values94 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal94 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate94 rest rows t r i outside

theorem pairedStage94 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_30 : 196608 ≤ limits "vto_copy_30") (cap_candidate_vto_copy_30 : 196608 ≤ limits "candidate_vto_copy_30") (cap_vslice_backward_3 : 393216 ≤ limits "vslice_backward_3") (cap_candidate_vslice_backward_3 : 393216 ≤ limits "candidate_vslice_backward_3") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_30" off = t.mem "candidate_vto_copy_30" off) :
    ∃ a b, StageResult (model rest) limits original94.surfaceBody candidate94.surfaceBody written94 s t a b := by
  simpa only [widthOriginal94_exact,widthCandidate94_exact,written94] using
    pairedAt94 rest limits s t 393216 (Nat.le_refl _) cap_vto_copy_30 cap_candidate_vto_copy_30 cap_vslice_backward_3 cap_candidate_vslice_backward_3 same0

#axiomsClean pairedAt94

#axiomsClean pairedStage94
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
