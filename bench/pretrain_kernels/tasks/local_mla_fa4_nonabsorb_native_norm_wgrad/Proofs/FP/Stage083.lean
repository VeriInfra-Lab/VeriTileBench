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

def widthOriginal83 (rows : Nat) : ComputeKernel :=
  let vto_copy_28_ptr : RegionName := "vto_copy_28"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r83_z = tl.arange($(rows))
    r83_value = tl.where(((((r83_z / $(1536)) % $(256)) >= $(128)) & (((r83_z / $(1536)) % $(256)) < $(256)) & ((((r83_z / $(1536)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(vto_copy_28_ptr) + ((((r83_z / $(192)) % $(8)) * $(24576)) + (((((r83_z / $(1536)) % $(256)) - $(128)) % $(128)) * $(192)) + (r83_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r83_value = r83_value.to(tl.bfloat16)
    r83_value = tl.broadcast_to(r83_value, [$(rows)])
    tl.store($(vslice_backward_1_ptr) + r83_z, r83_value)
  }

theorem widthOriginal83_exact : widthOriginal83 393216=original83 := rfl

def runOriginal83 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal83 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal83,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal83 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "vto_copy_28") (fit : rows≤393216) (out : rows≤b "vslice_backward_1") :
    Safety.traceSafeList (model rest) b (widthOriginal83 rows).surfaceBody s := by
  simp [widthOriginal83,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal83 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_1" ∨ rows ≤ i) :
    (runOriginal83 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal83]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_1" _ _ r i outside

#axiomsClean safeOriginal83
#axiomsClean frameOriginal83

def widthCandidate83 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  triton {
    r83_z = tl.arange($(rows))
    r83_value = tl.where(((((r83_z / $(1536)) % $(256)) >= $(128)) & (((r83_z / $(1536)) % $(256)) < $(256)) & ((((r83_z / $(1536)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(candidate_vto_copy_28_ptr) + ((((r83_z / $(192)) % $(8)) * $(24576)) + (((((r83_z / $(1536)) % $(256)) - $(128)) % $(128)) * $(192)) + (r83_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r83_value = r83_value.to(tl.bfloat16)
    r83_value = tl.broadcast_to(r83_value, [$(rows)])
    tl.store($(candidate_vslice_backward_1_ptr) + r83_z, r83_value)
  }

theorem widthCandidate83_exact : widthCandidate83 393216=candidate83 := rfl

def runCandidate83 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate83 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate83,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate83 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "candidate_vto_copy_28") (fit : rows≤393216) (out : rows≤b "candidate_vslice_backward_1") :
    Safety.traceSafeList (model rest) b (widthCandidate83 rows).surfaceBody s := by
  simp [widthCandidate83,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate83 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_1" ∨ rows ≤ i) :
    (runCandidate83 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate83]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_1" _ _ r i outside

#axiomsClean safeCandidate83
#axiomsClean frameCandidate83

theorem values83 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_28" off=t.mem "candidate_vto_copy_28" off)
    (j : Fin rows) :
    (runOriginal83 rest rows s).val.mem "vslice_backward_1" j.val =
      (runCandidate83 rest rows t).val.mem "candidate_vslice_backward_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal83,runCandidate83]
  rw [PointwiseScratch.dense_at rows "vslice_backward_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values83

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written83 : RegionPair := ⟨"vslice_backward_1","candidate_vslice_backward_1",393216⟩

attribute [local irreducible] runOriginal83 runCandidate83 in
theorem pairedAt83 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vto_copy_28 : 196608 ≤ limits "vto_copy_28") (cap_candidate_vto_copy_28 : 196608 ≤ limits "candidate_vto_copy_28") (cap_vslice_backward_1 : 393216 ≤ limits "vslice_backward_1") (cap_candidate_vslice_backward_1 : 393216 ≤ limits "candidate_vslice_backward_1") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_28" off = t.mem "candidate_vto_copy_28" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal83 rows).surfaceBody (widthCandidate83 rows).surfaceBody
      ⟨"vslice_backward_1","candidate_vslice_backward_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal83 rest rows s limits cap_vto_copy_28 fit (fit.trans cap_vslice_backward_1)
  have rightSafe := safeCandidate83 rest rows t limits cap_candidate_vto_copy_28 fit (fit.trans cap_candidate_vslice_backward_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal83 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate83 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_1" i=b.mem "candidate_vslice_backward_1" i
    rw [ha,hb]
    exact values83 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal83 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate83 rest rows t r i outside

theorem pairedStage83 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_28 : 196608 ≤ limits "vto_copy_28") (cap_candidate_vto_copy_28 : 196608 ≤ limits "candidate_vto_copy_28") (cap_vslice_backward_1 : 393216 ≤ limits "vslice_backward_1") (cap_candidate_vslice_backward_1 : 393216 ≤ limits "candidate_vslice_backward_1") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_28" off = t.mem "candidate_vto_copy_28" off) :
    ∃ a b, StageResult (model rest) limits original83.surfaceBody candidate83.surfaceBody written83 s t a b := by
  simpa only [widthOriginal83_exact,widthCandidate83_exact,written83] using
    pairedAt83 rest limits s t 393216 (Nat.le_refl _) cap_vto_copy_28 cap_candidate_vto_copy_28 cap_vslice_backward_1 cap_candidate_vslice_backward_1 same0

#axiomsClean pairedAt83

#axiomsClean pairedStage83
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
