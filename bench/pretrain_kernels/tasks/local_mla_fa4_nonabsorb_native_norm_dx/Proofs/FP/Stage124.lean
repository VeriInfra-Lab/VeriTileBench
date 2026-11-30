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

def widthOriginal124 (rows : Nat) : ComputeKernel :=
  let vslice_backward_6_ptr : RegionName := "vslice_backward_6"
  let vslice_backward_7_ptr : RegionName := "vslice_backward_7"
  let vadd_16_ptr : RegionName := "vadd_16"
  triton {
    r124_z = tl.arange($(rows))
    r124_value = (tl.load($(vslice_backward_6_ptr) + ((((r124_z / $(8192)) % $(2)) * $(8192)) + (((r124_z / $(64)) % $(128)) * $(64)) + (r124_z % $(64))), dtype=tl.bfloat16) + tl.load($(vslice_backward_7_ptr) + ((((r124_z / $(8192)) % $(2)) * $(8192)) + (((r124_z / $(64)) % $(128)) * $(64)) + (r124_z % $(64))), dtype=tl.bfloat16))
    r124_value = r124_value.to(tl.bfloat16)
    r124_value = tl.broadcast_to(r124_value, [$(rows)])
    tl.store($(vadd_16_ptr) + r124_z, r124_value)
  }

theorem widthOriginal124_exact : widthOriginal124 16384=original124 := rfl

def runOriginal124 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal124 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal124,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal124 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vslice_backward_6") (lower1 : 16384≤b "vslice_backward_7") (fit : rows≤16384) (out : rows≤b "vadd_16") :
    Safety.traceSafeList (model rest) b (widthOriginal124 rows).surfaceBody s := by
  simp [widthOriginal124,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal124 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_16" ∨ rows ≤ i) :
    (runOriginal124 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal124]
  exact DenseRoundtrip.dense_frame rows "vadd_16" _ _ r i outside

#axiomsClean safeOriginal124
#axiomsClean frameOriginal124

def widthCandidate124 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_6_ptr : RegionName := "candidate_vslice_backward_6"
  let candidate_vslice_backward_7_ptr : RegionName := "candidate_vslice_backward_7"
  let candidate_vadd_16_ptr : RegionName := "candidate_vadd_16"
  triton {
    r124_z = tl.arange($(rows))
    r124_value = (tl.load($(candidate_vslice_backward_6_ptr) + ((((r124_z / $(8192)) % $(2)) * $(8192)) + (((r124_z / $(64)) % $(128)) * $(64)) + (r124_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_7_ptr) + ((((r124_z / $(8192)) % $(2)) * $(8192)) + (((r124_z / $(64)) % $(128)) * $(64)) + (r124_z % $(64))), dtype=tl.bfloat16))
    r124_value = r124_value.to(tl.bfloat16)
    r124_value = tl.broadcast_to(r124_value, [$(rows)])
    tl.store($(candidate_vadd_16_ptr) + r124_z, r124_value)
  }

theorem widthCandidate124_exact : widthCandidate124 16384=candidate124 := rfl

def runCandidate124 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate124 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate124,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate124 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vslice_backward_6") (lower1 : 16384≤b "candidate_vslice_backward_7") (fit : rows≤16384) (out : rows≤b "candidate_vadd_16") :
    Safety.traceSafeList (model rest) b (widthCandidate124 rows).surfaceBody s := by
  simp [widthCandidate124,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate124 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_16" ∨ rows ≤ i) :
    (runCandidate124 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate124]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_16" _ _ r i outside

#axiomsClean safeCandidate124
#axiomsClean frameCandidate124

theorem values124 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤16384)
    (same0 : ∀ off, off<16384 → s.mem "vslice_backward_6" off=t.mem "candidate_vslice_backward_6" off) (same1 : ∀ off, off<16384 → s.mem "vslice_backward_7" off=t.mem "candidate_vslice_backward_7" off)
    (j : Fin rows) :
    (runOriginal124 rest rows s).val.mem "vadd_16" j.val =
      (runCandidate124 rest rows t).val.mem "candidate_vadd_16" j.val := by
  have inside := j.isLt
  simp only [runOriginal124,runCandidate124]
  rw [PointwiseScratch.dense_at rows "vadd_16" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_16" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values124

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written124 : RegionPair := ⟨"vadd_16","candidate_vadd_16",16384⟩

attribute [local irreducible] runOriginal124 runCandidate124 in
theorem pairedAt124 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16384) (cap_vslice_backward_6 : 16384 ≤ limits "vslice_backward_6") (cap_vslice_backward_7 : 16384 ≤ limits "vslice_backward_7") (cap_candidate_vslice_backward_6 : 16384 ≤ limits "candidate_vslice_backward_6") (cap_candidate_vslice_backward_7 : 16384 ≤ limits "candidate_vslice_backward_7") (cap_vadd_16 : 16384 ≤ limits "vadd_16") (cap_candidate_vadd_16 : 16384 ≤ limits "candidate_vadd_16") (same0 : ∀ off, off < 16384 → s.mem "vslice_backward_6" off = t.mem "candidate_vslice_backward_6" off) (same1 : ∀ off, off < 16384 → s.mem "vslice_backward_7" off = t.mem "candidate_vslice_backward_7" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal124 rows).surfaceBody (widthCandidate124 rows).surfaceBody
      ⟨"vadd_16","candidate_vadd_16",rows⟩ s t a b := by
  have leftSafe := safeOriginal124 rest rows s limits cap_vslice_backward_6 cap_vslice_backward_7 fit (fit.trans cap_vadd_16)
  have rightSafe := safeCandidate124 rest rows t limits cap_candidate_vslice_backward_6 cap_candidate_vslice_backward_7 fit (fit.trans cap_candidate_vadd_16)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal124 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate124 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_16" i=b.mem "candidate_vadd_16" i
    rw [ha,hb]
    exact values124 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal124 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate124 rest rows t r i outside

theorem pairedStage124 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vslice_backward_6 : 16384 ≤ limits "vslice_backward_6") (cap_vslice_backward_7 : 16384 ≤ limits "vslice_backward_7") (cap_candidate_vslice_backward_6 : 16384 ≤ limits "candidate_vslice_backward_6") (cap_candidate_vslice_backward_7 : 16384 ≤ limits "candidate_vslice_backward_7") (cap_vadd_16 : 16384 ≤ limits "vadd_16") (cap_candidate_vadd_16 : 16384 ≤ limits "candidate_vadd_16") (same0 : ∀ off, off < 16384 → s.mem "vslice_backward_6" off = t.mem "candidate_vslice_backward_6" off) (same1 : ∀ off, off < 16384 → s.mem "vslice_backward_7" off = t.mem "candidate_vslice_backward_7" off) :
    ∃ a b, StageResult (model rest) limits original124.surfaceBody candidate124.surfaceBody written124 s t a b := by
  simpa only [widthOriginal124_exact,widthCandidate124_exact,written124] using
    pairedAt124 rest limits s t 16384 (Nat.le_refl _) cap_vslice_backward_6 cap_vslice_backward_7 cap_candidate_vslice_backward_6 cap_candidate_vslice_backward_7 cap_vadd_16 cap_candidate_vadd_16 same0 same1

#axiomsClean pairedAt124

#axiomsClean pairedStage124
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
