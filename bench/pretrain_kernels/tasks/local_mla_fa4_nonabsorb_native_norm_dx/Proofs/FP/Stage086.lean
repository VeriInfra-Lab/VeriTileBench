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

def widthOriginal86 (rows : Nat) : ComputeKernel :=
  let vto_copy_28_ptr : RegionName := "vto_copy_28"
  let vslice_backward_2_ptr : RegionName := "vslice_backward_2"
  triton {
    r86_z = tl.arange($(rows))
    r86_value = tl.where(((((r86_z / $(1536)) % $(256)) >= $(128)) & (((r86_z / $(1536)) % $(256)) < $(256)) & ((((r86_z / $(1536)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(vto_copy_28_ptr) + ((((r86_z / $(192)) % $(8)) * $(24576)) + (((((r86_z / $(1536)) % $(256)) - $(128)) % $(128)) * $(192)) + (r86_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r86_value = r86_value.to(tl.bfloat16)
    r86_value = tl.broadcast_to(r86_value, [$(rows)])
    tl.store($(vslice_backward_2_ptr) + r86_z, r86_value)
  }

theorem widthOriginal86_exact : widthOriginal86 393216=original86 := rfl

def runOriginal86 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal86 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal86,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal86 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "vto_copy_28") (fit : rows≤393216) (out : rows≤b "vslice_backward_2") :
    Safety.traceSafeList (model rest) b (widthOriginal86 rows).surfaceBody s := by
  simp [widthOriginal86,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal86 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_2" ∨ rows ≤ i) :
    (runOriginal86 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal86]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_2" _ _ r i outside

#axiomsClean safeOriginal86
#axiomsClean frameOriginal86

def widthCandidate86 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  let candidate_vslice_backward_2_ptr : RegionName := "candidate_vslice_backward_2"
  triton {
    r86_z = tl.arange($(rows))
    r86_value = tl.where(((((r86_z / $(1536)) % $(256)) >= $(128)) & (((r86_z / $(1536)) % $(256)) < $(256)) & ((((r86_z / $(1536)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(candidate_vto_copy_28_ptr) + ((((r86_z / $(192)) % $(8)) * $(24576)) + (((((r86_z / $(1536)) % $(256)) - $(128)) % $(128)) * $(192)) + (r86_z % $(192))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r86_value = r86_value.to(tl.bfloat16)
    r86_value = tl.broadcast_to(r86_value, [$(rows)])
    tl.store($(candidate_vslice_backward_2_ptr) + r86_z, r86_value)
  }

theorem widthCandidate86_exact : widthCandidate86 393216=candidate86 := rfl

def runCandidate86 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate86 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate86,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate86 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "candidate_vto_copy_28") (fit : rows≤393216) (out : rows≤b "candidate_vslice_backward_2") :
    Safety.traceSafeList (model rest) b (widthCandidate86 rows).surfaceBody s := by
  simp [widthCandidate86,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate86 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_2" ∨ rows ≤ i) :
    (runCandidate86 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate86]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_2" _ _ r i outside

#axiomsClean safeCandidate86
#axiomsClean frameCandidate86

theorem values86 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<196608 → s.mem "vto_copy_28" off=t.mem "candidate_vto_copy_28" off)
    (j : Fin rows) :
    (runOriginal86 rest rows s).val.mem "vslice_backward_2" j.val =
      (runCandidate86 rest rows t).val.mem "candidate_vslice_backward_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal86,runCandidate86]
  rw [PointwiseScratch.dense_at rows "vslice_backward_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values86

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written86 : RegionPair := ⟨"vslice_backward_2","candidate_vslice_backward_2",393216⟩

attribute [local irreducible] runOriginal86 runCandidate86 in
theorem pairedAt86 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vto_copy_28 : 196608 ≤ limits "vto_copy_28") (cap_candidate_vto_copy_28 : 196608 ≤ limits "candidate_vto_copy_28") (cap_vslice_backward_2 : 393216 ≤ limits "vslice_backward_2") (cap_candidate_vslice_backward_2 : 393216 ≤ limits "candidate_vslice_backward_2") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_28" off = t.mem "candidate_vto_copy_28" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal86 rows).surfaceBody (widthCandidate86 rows).surfaceBody
      ⟨"vslice_backward_2","candidate_vslice_backward_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal86 rest rows s limits cap_vto_copy_28 fit (fit.trans cap_vslice_backward_2)
  have rightSafe := safeCandidate86 rest rows t limits cap_candidate_vto_copy_28 fit (fit.trans cap_candidate_vslice_backward_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal86 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate86 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_2" i=b.mem "candidate_vslice_backward_2" i
    rw [ha,hb]
    exact values86 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal86 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate86 rest rows t r i outside

theorem pairedStage86 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_28 : 196608 ≤ limits "vto_copy_28") (cap_candidate_vto_copy_28 : 196608 ≤ limits "candidate_vto_copy_28") (cap_vslice_backward_2 : 393216 ≤ limits "vslice_backward_2") (cap_candidate_vslice_backward_2 : 393216 ≤ limits "candidate_vslice_backward_2") (same0 : ∀ off, off < 196608 → s.mem "vto_copy_28" off = t.mem "candidate_vto_copy_28" off) :
    ∃ a b, StageResult (model rest) limits original86.surfaceBody candidate86.surfaceBody written86 s t a b := by
  simpa only [widthOriginal86_exact,widthCandidate86_exact,written86] using
    pairedAt86 rest limits s t 393216 (Nat.le_refl _) cap_vto_copy_28 cap_candidate_vto_copy_28 cap_vslice_backward_2 cap_candidate_vslice_backward_2 same0

#axiomsClean pairedAt86

#axiomsClean pairedStage86
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
