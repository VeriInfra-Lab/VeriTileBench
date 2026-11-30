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

def widthOriginal107 (rows : Nat) : ComputeKernel :=
  let vadd_11_ptr : RegionName := "vadd_11"
  let vselect_backward_ptr : RegionName := "vselect_backward"
  triton {
    r107_z = tl.arange($(rows))
    r107_value = tl.where(($(0) == $(0)), tl.load($(vadd_11_ptr) + ((((r107_z / $(256)) % $(256)) * $(256)) + (r107_z % $(256))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r107_value = r107_value.to(tl.bfloat16)
    r107_value = tl.broadcast_to(r107_value, [$(rows)])
    tl.store($(vselect_backward_ptr) + r107_z, r107_value)
  }

theorem widthOriginal107_exact : widthOriginal107 65536=original107 := rfl

def runOriginal107 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal107 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal107,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal107 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vadd_11") (fit : rows≤65536) (out : rows≤b "vselect_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal107 rows).surfaceBody s := by
  simp [widthOriginal107,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal107 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vselect_backward" ∨ rows ≤ i) :
    (runOriginal107 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal107]
  exact DenseRoundtrip.dense_frame rows "vselect_backward" _ _ r i outside

#axiomsClean safeOriginal107
#axiomsClean frameOriginal107

def widthCandidate107 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_11_ptr : RegionName := "candidate_vadd_11"
  let candidate_vselect_backward_ptr : RegionName := "candidate_vselect_backward"
  triton {
    r107_z = tl.arange($(rows))
    r107_value = tl.where(($(0) == $(0)), tl.load($(candidate_vadd_11_ptr) + ((((r107_z / $(256)) % $(256)) * $(256)) + (r107_z % $(256))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r107_value = r107_value.to(tl.bfloat16)
    r107_value = tl.broadcast_to(r107_value, [$(rows)])
    tl.store($(candidate_vselect_backward_ptr) + r107_z, r107_value)
  }

theorem widthCandidate107_exact : widthCandidate107 65536=candidate107 := rfl

def runCandidate107 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate107 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate107,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate107 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vadd_11") (fit : rows≤65536) (out : rows≤b "candidate_vselect_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate107 rows).surfaceBody s := by
  simp [widthCandidate107,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate107 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vselect_backward" ∨ rows ≤ i) :
    (runCandidate107 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate107]
  exact DenseRoundtrip.dense_frame rows "candidate_vselect_backward" _ _ r i outside

#axiomsClean safeCandidate107
#axiomsClean frameCandidate107

theorem values107 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vadd_11" off=t.mem "candidate_vadd_11" off)
    (j : Fin rows) :
    (runOriginal107 rest rows s).val.mem "vselect_backward" j.val =
      (runCandidate107 rest rows t).val.mem "candidate_vselect_backward" j.val := by
  have inside := j.isLt
  simp only [runOriginal107,runCandidate107]
  rw [PointwiseScratch.dense_at rows "vselect_backward" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vselect_backward" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values107

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written107 : RegionPair := ⟨"vselect_backward","candidate_vselect_backward",65536⟩

attribute [local irreducible] runOriginal107 runCandidate107 in
theorem pairedAt107 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vadd_11 : 65536 ≤ limits "vadd_11") (cap_candidate_vadd_11 : 65536 ≤ limits "candidate_vadd_11") (cap_vselect_backward : 65536 ≤ limits "vselect_backward") (cap_candidate_vselect_backward : 65536 ≤ limits "candidate_vselect_backward") (same0 : ∀ off, off < 65536 → s.mem "vadd_11" off = t.mem "candidate_vadd_11" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal107 rows).surfaceBody (widthCandidate107 rows).surfaceBody
      ⟨"vselect_backward","candidate_vselect_backward",rows⟩ s t a b := by
  have leftSafe := safeOriginal107 rest rows s limits cap_vadd_11 fit (fit.trans cap_vselect_backward)
  have rightSafe := safeCandidate107 rest rows t limits cap_candidate_vadd_11 fit (fit.trans cap_candidate_vselect_backward)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal107 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate107 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vselect_backward" i=b.mem "candidate_vselect_backward" i
    rw [ha,hb]
    exact values107 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal107 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate107 rest rows t r i outside

theorem pairedStage107 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_11 : 65536 ≤ limits "vadd_11") (cap_candidate_vadd_11 : 65536 ≤ limits "candidate_vadd_11") (cap_vselect_backward : 65536 ≤ limits "vselect_backward") (cap_candidate_vselect_backward : 65536 ≤ limits "candidate_vselect_backward") (same0 : ∀ off, off < 65536 → s.mem "vadd_11" off = t.mem "candidate_vadd_11" off) :
    ∃ a b, StageResult (model rest) limits original107.surfaceBody candidate107.surfaceBody written107 s t a b := by
  simpa only [widthOriginal107_exact,widthCandidate107_exact,written107] using
    pairedAt107 rest limits s t 65536 (Nat.le_refl _) cap_vadd_11 cap_candidate_vadd_11 cap_vselect_backward cap_candidate_vselect_backward same0

#axiomsClean pairedAt107

#axiomsClean pairedStage107
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
