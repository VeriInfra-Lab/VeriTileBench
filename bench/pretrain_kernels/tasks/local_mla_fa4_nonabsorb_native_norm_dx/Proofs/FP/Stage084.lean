import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal84 (rows : Nat) : ComputeKernel :=
  let vto_copy_27_ptr : RegionName := "vto_copy_27"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r84_z = tl.arange($(rows))
    r84_value = tl.where(((((r84_z / $(1536)) % $(256)) >= $(128)) & (((r84_z / $(1536)) % $(256)) < $(256)) & ((((r84_z / $(1536)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(vto_copy_27_ptr) + ((((r84_z / $(192)) % $(8)) * $(24576)) + (((((r84_z / $(1536)) % $(256)) - $(128)) % $(128)) * $(192)) + (r84_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r84_value = r84_value.to(tl.bfloat16)
    r84_value = tl.broadcast_to(r84_value, [$(rows)])
    tl.store($(vslice_backward_1_ptr) + r84_z, r84_value)
  }

theorem widthOriginal84_exact : widthOriginal84 393216=original84 := rfl

def runOriginal84 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal84 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal84 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "vto_copy_27") (fit : rows≤393216) (out : rows≤b "vslice_backward_1") :
    Safety.traceSafeList (model rest) b (widthOriginal84 rows).surfaceBody s := by
  simp [widthOriginal84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal84 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_1" ∨ rows ≤ i) :
    (runOriginal84 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal84]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_1" _ _ r i outside

#axiomsClean safeOriginal84
#axiomsClean frameOriginal84

def widthCandidate84 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  triton {
    r84_z = tl.arange($(rows))
    r84_value = tl.where(((((r84_z / $(1536)) % $(256)) >= $(128)) & (((r84_z / $(1536)) % $(256)) < $(256)) & ((((r84_z / $(1536)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(candidate_vto_copy_27_ptr) + ((((r84_z / $(192)) % $(8)) * $(24576)) + (((((r84_z / $(1536)) % $(256)) - $(128)) % $(128)) * $(192)) + (r84_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r84_value = r84_value.to(tl.bfloat16)
    r84_value = tl.broadcast_to(r84_value, [$(rows)])
    tl.store($(candidate_vslice_backward_1_ptr) + r84_z, r84_value)
  }

theorem widthCandidate84_exact : widthCandidate84 393216=candidate84 := rfl

def runCandidate84 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate84 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate84 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "candidate_vto_copy_27") (fit : rows≤393216) (out : rows≤b "candidate_vslice_backward_1") :
    Safety.traceSafeList (model rest) b (widthCandidate84 rows).surfaceBody s := by
  simp [widthCandidate84,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate84 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_1" ∨ rows ≤ i) :
    (runCandidate84 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate84]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_1" _ _ r i outside

#axiomsClean safeCandidate84
#axiomsClean frameCandidate84

theorem values84 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_27" off=t.mem "candidate_vto_copy_27" off)
    (j : Fin rows) :
    (runOriginal84 rest rows s).val.mem "vslice_backward_1" j.val =
      (runCandidate84 rest rows t).val.mem "candidate_vslice_backward_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal84,runCandidate84]
  rw [PointwiseScratch.dense_at rows "vslice_backward_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values84

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written84 : RegionPair := ⟨"vslice_backward_1","candidate_vslice_backward_1",393216⟩

attribute [local irreducible] runOriginal84 runCandidate84 in
theorem pairedAt84 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vto_copy_27 : 196608 ≤ limits "vto_copy_27") (cap_candidate_vto_copy_27 : 196608 ≤ limits "candidate_vto_copy_27") (cap_vslice_backward_1 : 393216 ≤ limits "vslice_backward_1") (cap_candidate_vslice_backward_1 : 393216 ≤ limits "candidate_vslice_backward_1") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_27" off = t.mem "candidate_vto_copy_27" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal84 rows).surfaceBody (widthCandidate84 rows).surfaceBody
      ⟨"vslice_backward_1","candidate_vslice_backward_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal84 rest rows s limits cap_vto_copy_27 fit (fit.trans cap_vslice_backward_1)
  have rightSafe := safeCandidate84 rest rows t limits cap_candidate_vto_copy_27 fit (fit.trans cap_candidate_vslice_backward_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal84 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate84 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_1" i=b.mem "candidate_vslice_backward_1" i
    rw [ha,hb]
    exact values84 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal84 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate84 rest rows t r i outside

theorem pairedStage84 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_27 : 196608 ≤ limits "vto_copy_27") (cap_candidate_vto_copy_27 : 196608 ≤ limits "candidate_vto_copy_27") (cap_vslice_backward_1 : 393216 ≤ limits "vslice_backward_1") (cap_candidate_vslice_backward_1 : 393216 ≤ limits "candidate_vslice_backward_1") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_27" off = t.mem "candidate_vto_copy_27" off) :
    ∃ a b, StageResult (model rest) limits original84.surfaceBody candidate84.surfaceBody written84 s t a b := by
  simpa only [widthOriginal84_exact,widthCandidate84_exact,written84] using
    pairedAt84 rest limits s t 393216 (Nat.le_refl _) cap_vto_copy_27 cap_candidate_vto_copy_27 cap_vslice_backward_1 cap_candidate_vslice_backward_1 same0

#axiomsClean pairedAt84

#axiomsClean pairedStage84
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
