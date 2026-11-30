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

def widthOriginal102 (rows : Nat) : ComputeKernel :=
  let vslice_backward_2_ptr : RegionName := "vslice_backward_2"
  let vslice_backward_5_ptr : RegionName := "vslice_backward_5"
  let vadd_10_ptr : RegionName := "vadd_10"
  triton {
    r102_z = tl.arange($(rows))
    r102_value = (tl.load($(vslice_backward_2_ptr) + ((((r102_z / $(1536)) % $(256)) * $(1536)) + (((r102_z / $(192)) % $(8)) * $(192)) + (r102_z % $(192))), dtype=tl.bfloat16) + tl.load($(vslice_backward_5_ptr) + ((((r102_z / $(1536)) % $(256)) * $(1536)) + (((r102_z / $(192)) % $(8)) * $(192)) + (r102_z % $(192))), dtype=tl.bfloat16))
    r102_value = r102_value.to(tl.bfloat16)
    r102_value = tl.broadcast_to(r102_value, [$(rows)])
    tl.store($(vadd_10_ptr) + r102_z, r102_value)
  }

theorem widthOriginal102_exact : widthOriginal102 393216=original102 := rfl

def runOriginal102 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal102 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal102,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal102 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vslice_backward_2") (lower1 : 393216≤b "vslice_backward_5") (fit : rows≤393216) (out : rows≤b "vadd_10") :
    Safety.traceSafeList (model rest) b (widthOriginal102 rows).surfaceBody s := by
  simp [widthOriginal102,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal102 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_10" ∨ rows ≤ i) :
    (runOriginal102 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal102]
  exact DenseRoundtrip.dense_frame rows "vadd_10" _ _ r i outside

#axiomsClean safeOriginal102
#axiomsClean frameOriginal102

def widthCandidate102 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_2_ptr : RegionName := "candidate_vslice_backward_2"
  let candidate_vslice_backward_5_ptr : RegionName := "candidate_vslice_backward_5"
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  triton {
    r102_z = tl.arange($(rows))
    r102_value = (tl.load($(candidate_vslice_backward_2_ptr) + ((((r102_z / $(1536)) % $(256)) * $(1536)) + (((r102_z / $(192)) % $(8)) * $(192)) + (r102_z % $(192))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_5_ptr) + ((((r102_z / $(1536)) % $(256)) * $(1536)) + (((r102_z / $(192)) % $(8)) * $(192)) + (r102_z % $(192))), dtype=tl.bfloat16))
    r102_value = r102_value.to(tl.bfloat16)
    r102_value = tl.broadcast_to(r102_value, [$(rows)])
    tl.store($(candidate_vadd_10_ptr) + r102_z, r102_value)
  }

theorem widthCandidate102_exact : widthCandidate102 393216=candidate102 := rfl

def runCandidate102 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate102 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate102,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate102 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vslice_backward_2") (lower1 : 393216≤b "candidate_vslice_backward_5") (fit : rows≤393216) (out : rows≤b "candidate_vadd_10") :
    Safety.traceSafeList (model rest) b (widthCandidate102 rows).surfaceBody s := by
  simp [widthCandidate102,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate102 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_10" ∨ rows ≤ i) :
    (runCandidate102 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate102]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_10" _ _ r i outside

#axiomsClean safeCandidate102
#axiomsClean frameCandidate102

theorem values102 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<393216 → s.mem "vslice_backward_2" off=t.mem "candidate_vslice_backward_2" off) (same1 : ∀ off, off<393216 → s.mem "vslice_backward_5" off=t.mem "candidate_vslice_backward_5" off)
    (j : Fin rows) :
    (runOriginal102 rest rows s).val.mem "vadd_10" j.val =
      (runCandidate102 rest rows t).val.mem "candidate_vadd_10" j.val := by
  have inside := j.isLt
  simp only [runOriginal102,runCandidate102]
  rw [PointwiseScratch.dense_at rows "vadd_10" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_10" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values102

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written102 : RegionPair := ⟨"vadd_10","candidate_vadd_10",393216⟩

attribute [local irreducible] runOriginal102 runCandidate102 in
theorem pairedAt102 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vslice_backward_2 : 393216 ≤ limits "vslice_backward_2") (cap_vslice_backward_5 : 393216 ≤ limits "vslice_backward_5") (cap_candidate_vslice_backward_2 : 393216 ≤ limits "candidate_vslice_backward_2") (cap_candidate_vslice_backward_5 : 393216 ≤ limits "candidate_vslice_backward_5") (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (same0 : ∀ off, off < 393216 → s.mem "vslice_backward_2" off = t.mem "candidate_vslice_backward_2" off) (same1 : ∀ off, off < 393216 → s.mem "vslice_backward_5" off = t.mem "candidate_vslice_backward_5" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal102 rows).surfaceBody (widthCandidate102 rows).surfaceBody
      ⟨"vadd_10","candidate_vadd_10",rows⟩ s t a b := by
  have leftSafe := safeOriginal102 rest rows s limits cap_vslice_backward_2 cap_vslice_backward_5 fit (fit.trans cap_vadd_10)
  have rightSafe := safeCandidate102 rest rows t limits cap_candidate_vslice_backward_2 cap_candidate_vslice_backward_5 fit (fit.trans cap_candidate_vadd_10)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal102 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate102 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_10" i=b.mem "candidate_vadd_10" i
    rw [ha,hb]
    exact values102 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal102 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate102 rest rows t r i outside

theorem pairedStage102 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vslice_backward_2 : 393216 ≤ limits "vslice_backward_2") (cap_vslice_backward_5 : 393216 ≤ limits "vslice_backward_5") (cap_candidate_vslice_backward_2 : 393216 ≤ limits "candidate_vslice_backward_2") (cap_candidate_vslice_backward_5 : 393216 ≤ limits "candidate_vslice_backward_5") (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (same0 : ∀ off, off < 393216 → s.mem "vslice_backward_2" off = t.mem "candidate_vslice_backward_2" off) (same1 : ∀ off, off < 393216 → s.mem "vslice_backward_5" off = t.mem "candidate_vslice_backward_5" off) :
    ∃ a b, StageResult (model rest) limits original102.surfaceBody candidate102.surfaceBody written102 s t a b := by
  simpa only [widthOriginal102_exact,widthCandidate102_exact,written102] using
    pairedAt102 rest limits s t 393216 (Nat.le_refl _) cap_vslice_backward_2 cap_vslice_backward_5 cap_candidate_vslice_backward_2 cap_candidate_vslice_backward_5 cap_vadd_10 cap_candidate_vadd_10 same0 same1

#axiomsClean pairedAt102

#axiomsClean pairedStage102
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
