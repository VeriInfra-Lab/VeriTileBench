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

def widthOriginal98 (rows : Nat) : ComputeKernel :=
  let vto_copy_30_ptr : RegionName := "vto_copy_30"
  let vslice_backward_4_ptr : RegionName := "vslice_backward_4"
  triton {
    r98_z = tl.arange($(rows))
    r98_value = tl.where(((((r98_z / $(1536)) % $(256)) >= $(0)) & (((r98_z / $(1536)) % $(256)) < $(128)) & ((((r98_z / $(1536)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(vto_copy_30_ptr) + ((((r98_z / $(192)) % $(8)) * $(24576)) + (((((r98_z / $(1536)) % $(256)) - $(0)) % $(128)) * $(192)) + (r98_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r98_value = r98_value.to(tl.bfloat16)
    r98_value = tl.broadcast_to(r98_value, [$(rows)])
    tl.store($(vslice_backward_4_ptr) + r98_z, r98_value)
  }

theorem widthOriginal98_exact : widthOriginal98 393216=original98 := rfl

def runOriginal98 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal98 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal98,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal98 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "vto_copy_30") (fit : rows≤393216) (out : rows≤b "vslice_backward_4") :
    Safety.traceSafeList (model rest) b (widthOriginal98 rows).surfaceBody s := by
  simp [widthOriginal98,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal98 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_4" ∨ rows ≤ i) :
    (runOriginal98 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal98]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_4" _ _ r i outside

#axiomsClean safeOriginal98
#axiomsClean frameOriginal98

def widthCandidate98 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_30_ptr : RegionName := "candidate_vto_copy_30"
  let candidate_vslice_backward_4_ptr : RegionName := "candidate_vslice_backward_4"
  triton {
    r98_z = tl.arange($(rows))
    r98_value = tl.where(((((r98_z / $(1536)) % $(256)) >= $(0)) & (((r98_z / $(1536)) % $(256)) < $(128)) & ((((r98_z / $(1536)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vto_copy_30_ptr) + ((((r98_z / $(192)) % $(8)) * $(24576)) + (((((r98_z / $(1536)) % $(256)) - $(0)) % $(128)) * $(192)) + (r98_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r98_value = r98_value.to(tl.bfloat16)
    r98_value = tl.broadcast_to(r98_value, [$(rows)])
    tl.store($(candidate_vslice_backward_4_ptr) + r98_z, r98_value)
  }

theorem widthCandidate98_exact : widthCandidate98 393216=candidate98 := rfl

def runCandidate98 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate98 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate98,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate98 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "candidate_vto_copy_30") (fit : rows≤393216) (out : rows≤b "candidate_vslice_backward_4") :
    Safety.traceSafeList (model rest) b (widthCandidate98 rows).surfaceBody s := by
  simp [widthCandidate98,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate98 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_4" ∨ rows ≤ i) :
    (runCandidate98 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate98]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_4" _ _ r i outside

#axiomsClean safeCandidate98
#axiomsClean frameCandidate98

theorem values98 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_30" off=t.mem "candidate_vto_copy_30" off)
    (j : Fin rows) :
    (runOriginal98 rest rows s).val.mem "vslice_backward_4" j.val =
      (runCandidate98 rest rows t).val.mem "candidate_vslice_backward_4" j.val := by
  have inside := j.isLt
  simp only [runOriginal98,runCandidate98]
  rw [PointwiseScratch.dense_at rows "vslice_backward_4" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_4" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values98

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written98 : RegionPair := ⟨"vslice_backward_4","candidate_vslice_backward_4",393216⟩

attribute [local irreducible] runOriginal98 runCandidate98 in
theorem pairedAt98 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vto_copy_30 : 196608 ≤ limits "vto_copy_30") (cap_candidate_vto_copy_30 : 196608 ≤ limits "candidate_vto_copy_30") (cap_vslice_backward_4 : 393216 ≤ limits "vslice_backward_4") (cap_candidate_vslice_backward_4 : 393216 ≤ limits "candidate_vslice_backward_4") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_30" off = t.mem "candidate_vto_copy_30" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal98 rows).surfaceBody (widthCandidate98 rows).surfaceBody
      ⟨"vslice_backward_4","candidate_vslice_backward_4",rows⟩ s t a b := by
  have leftSafe := safeOriginal98 rest rows s limits cap_vto_copy_30 fit (fit.trans cap_vslice_backward_4)
  have rightSafe := safeCandidate98 rest rows t limits cap_candidate_vto_copy_30 fit (fit.trans cap_candidate_vslice_backward_4)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal98 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate98 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_4" i=b.mem "candidate_vslice_backward_4" i
    rw [ha,hb]
    exact values98 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal98 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate98 rest rows t r i outside

theorem pairedStage98 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_30 : 196608 ≤ limits "vto_copy_30") (cap_candidate_vto_copy_30 : 196608 ≤ limits "candidate_vto_copy_30") (cap_vslice_backward_4 : 393216 ≤ limits "vslice_backward_4") (cap_candidate_vslice_backward_4 : 393216 ≤ limits "candidate_vslice_backward_4") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_30" off = t.mem "candidate_vto_copy_30" off) :
    ∃ a b, StageResult (model rest) limits original98.surfaceBody candidate98.surfaceBody written98 s t a b := by
  simpa only [widthOriginal98_exact,widthCandidate98_exact,written98] using
    pairedAt98 rest limits s t 393216 (Nat.le_refl _) cap_vto_copy_30 cap_candidate_vto_copy_30 cap_vslice_backward_4 cap_candidate_vslice_backward_4 same0

#axiomsClean pairedAt98

#axiomsClean pairedStage98
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
