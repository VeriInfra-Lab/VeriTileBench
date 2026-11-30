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

def widthOriginal101 (rows : Nat) : ComputeKernel :=
  let vto_copy_31_ptr : RegionName := "vto_copy_31"
  let vslice_backward_5_ptr : RegionName := "vslice_backward_5"
  triton {
    r101_z = tl.arange($(rows))
    r101_value = tl.where(((((r101_z / $(1536)) % $(256)) >= $(0)) & (((r101_z / $(1536)) % $(256)) < $(128)) & ((((r101_z / $(1536)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(vto_copy_31_ptr) + ((((r101_z / $(192)) % $(8)) * $(24576)) + (((((r101_z / $(1536)) % $(256)) - $(0)) % $(128)) * $(192)) + (r101_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r101_value = r101_value.to(tl.bfloat16)
    r101_value = tl.broadcast_to(r101_value, [$(rows)])
    tl.store($(vslice_backward_5_ptr) + r101_z, r101_value)
  }

theorem widthOriginal101_exact : widthOriginal101 393216=original101 := rfl

def runOriginal101 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal101 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal101,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal101 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "vto_copy_31") (fit : rows≤393216) (out : rows≤b "vslice_backward_5") :
    Safety.traceSafeList (model rest) b (widthOriginal101 rows).surfaceBody s := by
  simp [widthOriginal101,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal101 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_5" ∨ rows ≤ i) :
    (runOriginal101 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal101]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_5" _ _ r i outside

#axiomsClean safeOriginal101
#axiomsClean frameOriginal101

def widthCandidate101 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_31_ptr : RegionName := "candidate_vto_copy_31"
  let candidate_vslice_backward_5_ptr : RegionName := "candidate_vslice_backward_5"
  triton {
    r101_z = tl.arange($(rows))
    r101_value = tl.where(((((r101_z / $(1536)) % $(256)) >= $(0)) & (((r101_z / $(1536)) % $(256)) < $(128)) & ((((r101_z / $(1536)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vto_copy_31_ptr) + ((((r101_z / $(192)) % $(8)) * $(24576)) + (((((r101_z / $(1536)) % $(256)) - $(0)) % $(128)) * $(192)) + (r101_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r101_value = r101_value.to(tl.bfloat16)
    r101_value = tl.broadcast_to(r101_value, [$(rows)])
    tl.store($(candidate_vslice_backward_5_ptr) + r101_z, r101_value)
  }

theorem widthCandidate101_exact : widthCandidate101 393216=candidate101 := rfl

def runCandidate101 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate101 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate101,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate101 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "candidate_vto_copy_31") (fit : rows≤393216) (out : rows≤b "candidate_vslice_backward_5") :
    Safety.traceSafeList (model rest) b (widthCandidate101 rows).surfaceBody s := by
  simp [widthCandidate101,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate101 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_5" ∨ rows ≤ i) :
    (runCandidate101 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate101]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_5" _ _ r i outside

#axiomsClean safeCandidate101
#axiomsClean frameCandidate101

theorem values101 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_31" off=t.mem "candidate_vto_copy_31" off)
    (j : Fin rows) :
    (runOriginal101 rest rows s).val.mem "vslice_backward_5" j.val =
      (runCandidate101 rest rows t).val.mem "candidate_vslice_backward_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal101,runCandidate101]
  rw [PointwiseScratch.dense_at rows "vslice_backward_5" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values101

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written101 : RegionPair := ⟨"vslice_backward_5","candidate_vslice_backward_5",393216⟩

attribute [local irreducible] runOriginal101 runCandidate101 in
theorem pairedAt101 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vto_copy_31 : 196608 ≤ limits "vto_copy_31") (cap_candidate_vto_copy_31 : 196608 ≤ limits "candidate_vto_copy_31") (cap_vslice_backward_5 : 393216 ≤ limits "vslice_backward_5") (cap_candidate_vslice_backward_5 : 393216 ≤ limits "candidate_vslice_backward_5") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_31" off = t.mem "candidate_vto_copy_31" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal101 rows).surfaceBody (widthCandidate101 rows).surfaceBody
      ⟨"vslice_backward_5","candidate_vslice_backward_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal101 rest rows s limits cap_vto_copy_31 fit (fit.trans cap_vslice_backward_5)
  have rightSafe := safeCandidate101 rest rows t limits cap_candidate_vto_copy_31 fit (fit.trans cap_candidate_vslice_backward_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal101 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate101 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_5" i=b.mem "candidate_vslice_backward_5" i
    rw [ha,hb]
    exact values101 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal101 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate101 rest rows t r i outside

theorem pairedStage101 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_31 : 196608 ≤ limits "vto_copy_31") (cap_candidate_vto_copy_31 : 196608 ≤ limits "candidate_vto_copy_31") (cap_vslice_backward_5 : 393216 ≤ limits "vslice_backward_5") (cap_candidate_vslice_backward_5 : 393216 ≤ limits "candidate_vslice_backward_5") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_31" off = t.mem "candidate_vto_copy_31" off) :
    ∃ a b, StageResult (model rest) limits original101.surfaceBody candidate101.surfaceBody written101 s t a b := by
  simpa only [widthOriginal101_exact,widthCandidate101_exact,written101] using
    pairedAt101 rest limits s t 393216 (Nat.le_refl _) cap_vto_copy_31 cap_candidate_vto_copy_31 cap_vslice_backward_5 cap_candidate_vslice_backward_5 same0

#axiomsClean pairedAt101

#axiomsClean pairedStage101
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
