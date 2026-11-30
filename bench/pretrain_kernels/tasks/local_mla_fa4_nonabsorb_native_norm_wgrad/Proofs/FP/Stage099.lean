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

def widthOriginal99 (rows : Nat) : ComputeKernel :=
  let vadd_10_ptr : RegionName := "vadd_10"
  let vselect_backward_ptr : RegionName := "vselect_backward"
  triton {
    r99_z = tl.arange($(rows))
    r99_value = tl.where(($(0) == $(0)), tl.load($(vadd_10_ptr) + ((((r99_z / $(256)) % $(256)) * $(256)) + (r99_z % $(256))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r99_value = r99_value.to(tl.bfloat16)
    r99_value = tl.broadcast_to(r99_value, [$(rows)])
    tl.store($(vselect_backward_ptr) + r99_z, r99_value)
  }

theorem widthOriginal99_exact : widthOriginal99 65536=original99 := rfl

def runOriginal99 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal99 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal99,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal99 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vadd_10") (fit : rows≤65536) (out : rows≤b "vselect_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal99 rows).surfaceBody s := by
  simp [widthOriginal99,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal99 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vselect_backward" ∨ rows ≤ i) :
    (runOriginal99 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal99]
  exact DenseRoundtrip.dense_frame rows "vselect_backward" _ _ r i outside

#axiomsClean safeOriginal99
#axiomsClean frameOriginal99

def widthCandidate99 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vselect_backward_ptr : RegionName := "candidate_vselect_backward"
  triton {
    r99_z = tl.arange($(rows))
    r99_value = tl.where(($(0) == $(0)), tl.load($(candidate_vadd_10_ptr) + ((((r99_z / $(256)) % $(256)) * $(256)) + (r99_z % $(256))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r99_value = r99_value.to(tl.bfloat16)
    r99_value = tl.broadcast_to(r99_value, [$(rows)])
    tl.store($(candidate_vselect_backward_ptr) + r99_z, r99_value)
  }

theorem widthCandidate99_exact : widthCandidate99 65536=candidate99 := rfl

def runCandidate99 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate99 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate99,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate99 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vadd_10") (fit : rows≤65536) (out : rows≤b "candidate_vselect_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate99 rows).surfaceBody s := by
  simp [widthCandidate99,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate99 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vselect_backward" ∨ rows ≤ i) :
    (runCandidate99 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate99]
  exact DenseRoundtrip.dense_frame rows "candidate_vselect_backward" _ _ r i outside

#axiomsClean safeCandidate99
#axiomsClean frameCandidate99

theorem values99 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vadd_10" off=t.mem "candidate_vadd_10" off)
    (j : Fin rows) :
    (runOriginal99 rest rows s).val.mem "vselect_backward" j.val =
      (runCandidate99 rest rows t).val.mem "candidate_vselect_backward" j.val := by
  have inside := j.isLt
  simp only [runOriginal99,runCandidate99]
  rw [PointwiseScratch.dense_at rows "vselect_backward" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vselect_backward" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values99

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written99 : RegionPair := ⟨"vselect_backward","candidate_vselect_backward",65536⟩

attribute [local irreducible] runOriginal99 runCandidate99 in
theorem pairedAt99 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vadd_10 : 65536 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 65536 ≤ limits "candidate_vadd_10") (cap_vselect_backward : 65536 ≤ limits "vselect_backward") (cap_candidate_vselect_backward : 65536 ≤ limits "candidate_vselect_backward") (same0 : ∀ off, off < 65536 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal99 rows).surfaceBody (widthCandidate99 rows).surfaceBody
      ⟨"vselect_backward","candidate_vselect_backward",rows⟩ s t a b := by
  have leftSafe := safeOriginal99 rest rows s limits cap_vadd_10 fit (fit.trans cap_vselect_backward)
  have rightSafe := safeCandidate99 rest rows t limits cap_candidate_vadd_10 fit (fit.trans cap_candidate_vselect_backward)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal99 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate99 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vselect_backward" i=b.mem "candidate_vselect_backward" i
    rw [ha,hb]
    exact values99 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal99 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate99 rest rows t r i outside

theorem pairedStage99 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_10 : 65536 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 65536 ≤ limits "candidate_vadd_10") (cap_vselect_backward : 65536 ≤ limits "vselect_backward") (cap_candidate_vselect_backward : 65536 ≤ limits "candidate_vselect_backward") (same0 : ∀ off, off < 65536 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) :
    ∃ a b, StageResult (model rest) limits original99.surfaceBody candidate99.surfaceBody written99 s t a b := by
  simpa only [widthOriginal99_exact,widthCandidate99_exact,written99] using
    pairedAt99 rest limits s t 65536 (Nat.le_refl _) cap_vadd_10 cap_candidate_vadd_10 cap_vselect_backward cap_candidate_vselect_backward same0

#axiomsClean pairedAt99

#axiomsClean pairedStage99
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
