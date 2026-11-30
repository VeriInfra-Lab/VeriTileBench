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

def widthOriginal123 (rows : Nat) : ComputeKernel :=
  let vadd_13_ptr : RegionName := "vadd_13"
  let vslice_backward_7_ptr : RegionName := "vslice_backward_7"
  triton {
    r123_z = tl.arange($(rows))
    r123_value = tl.where((((r123_z % $(64)) >= $(0)) & ((r123_z % $(64)) < $(64)) & (((r123_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(vadd_13_ptr) + ((((r123_z / $(8192)) % $(2)) * $(4096)) + (((r123_z / $(64)) % $(128)) * $(32)) + ((((r123_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r123_value = r123_value.to(tl.bfloat16)
    r123_value = tl.broadcast_to(r123_value, [$(rows)])
    tl.store($(vslice_backward_7_ptr) + r123_z, r123_value)
  }

theorem widthOriginal123_exact : widthOriginal123 16384=original123 := rfl

def runOriginal123 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal123 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal123,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal123 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vadd_13") (fit : rows≤16384) (out : rows≤b "vslice_backward_7") :
    Safety.traceSafeList (model rest) b (widthOriginal123 rows).surfaceBody s := by
  simp [widthOriginal123,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal123 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_7" ∨ rows ≤ i) :
    (runOriginal123 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal123]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_7" _ _ r i outside

#axiomsClean safeOriginal123
#axiomsClean frameOriginal123

def widthCandidate123 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_13_ptr : RegionName := "candidate_vadd_13"
  let candidate_vslice_backward_7_ptr : RegionName := "candidate_vslice_backward_7"
  triton {
    r123_z = tl.arange($(rows))
    r123_value = tl.where((((r123_z % $(64)) >= $(0)) & ((r123_z % $(64)) < $(64)) & (((r123_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_13_ptr) + ((((r123_z / $(8192)) % $(2)) * $(4096)) + (((r123_z / $(64)) % $(128)) * $(32)) + ((((r123_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r123_value = r123_value.to(tl.bfloat16)
    r123_value = tl.broadcast_to(r123_value, [$(rows)])
    tl.store($(candidate_vslice_backward_7_ptr) + r123_z, r123_value)
  }

theorem widthCandidate123_exact : widthCandidate123 16384=candidate123 := rfl

def runCandidate123 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate123 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate123,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate123 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vadd_13") (fit : rows≤16384) (out : rows≤b "candidate_vslice_backward_7") :
    Safety.traceSafeList (model rest) b (widthCandidate123 rows).surfaceBody s := by
  simp [widthCandidate123,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate123 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_7" ∨ rows ≤ i) :
    (runCandidate123 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate123]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_7" _ _ r i outside

#axiomsClean safeCandidate123
#axiomsClean frameCandidate123

theorem values123 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤16384)
    (same0 : ∀ off, off<8192 → s.mem "vadd_13" off=t.mem "candidate_vadd_13" off)
    (j : Fin rows) :
    (runOriginal123 rest rows s).val.mem "vslice_backward_7" j.val =
      (runCandidate123 rest rows t).val.mem "candidate_vslice_backward_7" j.val := by
  have inside := j.isLt
  simp only [runOriginal123,runCandidate123]
  rw [PointwiseScratch.dense_at rows "vslice_backward_7" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_7" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values123

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written123 : RegionPair := ⟨"vslice_backward_7","candidate_vslice_backward_7",16384⟩

attribute [local irreducible] runOriginal123 runCandidate123 in
theorem pairedAt123 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16384) (cap_vadd_13 : 8192 ≤ limits "vadd_13") (cap_candidate_vadd_13 : 8192 ≤ limits "candidate_vadd_13") (cap_vslice_backward_7 : 16384 ≤ limits "vslice_backward_7") (cap_candidate_vslice_backward_7 : 16384 ≤ limits "candidate_vslice_backward_7") (same0 : ∀ off, off < 8192 → s.mem "vadd_13" off = t.mem "candidate_vadd_13" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal123 rows).surfaceBody (widthCandidate123 rows).surfaceBody
      ⟨"vslice_backward_7","candidate_vslice_backward_7",rows⟩ s t a b := by
  have leftSafe := safeOriginal123 rest rows s limits cap_vadd_13 fit (fit.trans cap_vslice_backward_7)
  have rightSafe := safeCandidate123 rest rows t limits cap_candidate_vadd_13 fit (fit.trans cap_candidate_vslice_backward_7)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal123 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate123 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_7" i=b.mem "candidate_vslice_backward_7" i
    rw [ha,hb]
    exact values123 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal123 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate123 rest rows t r i outside

theorem pairedStage123 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_13 : 8192 ≤ limits "vadd_13") (cap_candidate_vadd_13 : 8192 ≤ limits "candidate_vadd_13") (cap_vslice_backward_7 : 16384 ≤ limits "vslice_backward_7") (cap_candidate_vslice_backward_7 : 16384 ≤ limits "candidate_vslice_backward_7") (same0 : ∀ off, off < 8192 → s.mem "vadd_13" off = t.mem "candidate_vadd_13" off) :
    ∃ a b, StageResult (model rest) limits original123.surfaceBody candidate123.surfaceBody written123 s t a b := by
  simpa only [widthOriginal123_exact,widthCandidate123_exact,written123] using
    pairedAt123 rest limits s t 16384 (Nat.le_refl _) cap_vadd_13 cap_candidate_vadd_13 cap_vslice_backward_7 cap_candidate_vslice_backward_7 same0

#axiomsClean pairedAt123

#axiomsClean pairedStage123
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
