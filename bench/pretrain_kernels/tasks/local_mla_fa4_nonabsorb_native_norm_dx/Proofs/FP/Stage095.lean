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

def widthOriginal95 (rows : Nat) : ComputeKernel :=
  let vbmm_10_ptr : RegionName := "vbmm_10"
  let vslice_backward_3_ptr : RegionName := "vslice_backward_3"
  triton {
    r95_z = tl.arange($(rows))
    r95_value = tl.where(((((r95_z / $(1024)) % $(256)) >= $(0)) & (((r95_z / $(1024)) % $(256)) < $(128)) & ((((r95_z / $(1024)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(vbmm_10_ptr) + ((((((((r95_z / $(128)) % $(8)) * $(16384)) + ((((r95_z / $(1024)) % $(256)) - $(0)) * $(128)) + (r95_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r95_z / $(128)) % $(8)) * $(128)) + (((r95_z / $(1024)) % $(256)) - $(0))) % $(128)) * $(128)) + (r95_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r95_value = r95_value.to(tl.bfloat16)
    r95_value = tl.broadcast_to(r95_value, [$(rows)])
    tl.store($(vslice_backward_3_ptr) + r95_z, r95_value)
  }

theorem widthOriginal95_exact : widthOriginal95 262144=original95 := rfl

def runOriginal95 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal95 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal95,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal95 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vbmm_10") (fit : rows≤262144) (out : rows≤b "vslice_backward_3") :
    Safety.traceSafeList (model rest) b (widthOriginal95 rows).surfaceBody s := by
  simp [widthOriginal95,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal95 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_3" ∨ rows ≤ i) :
    (runOriginal95 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal95]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_3" _ _ r i outside

#axiomsClean safeOriginal95
#axiomsClean frameOriginal95

def widthCandidate95 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_10_ptr : RegionName := "candidate_vbmm_10"
  let candidate_vslice_backward_3_ptr : RegionName := "candidate_vslice_backward_3"
  triton {
    r95_z = tl.arange($(rows))
    r95_value = tl.where(((((r95_z / $(1024)) % $(256)) >= $(0)) & (((r95_z / $(1024)) % $(256)) < $(128)) & ((((r95_z / $(1024)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vbmm_10_ptr) + ((((((((r95_z / $(128)) % $(8)) * $(16384)) + ((((r95_z / $(1024)) % $(256)) - $(0)) * $(128)) + (r95_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r95_z / $(128)) % $(8)) * $(128)) + (((r95_z / $(1024)) % $(256)) - $(0))) % $(128)) * $(128)) + (r95_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r95_value = r95_value.to(tl.bfloat16)
    r95_value = tl.broadcast_to(r95_value, [$(rows)])
    tl.store($(candidate_vslice_backward_3_ptr) + r95_z, r95_value)
  }

theorem widthCandidate95_exact : widthCandidate95 262144=candidate95 := rfl

def runCandidate95 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate95 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate95,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate95 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vbmm_10") (fit : rows≤262144) (out : rows≤b "candidate_vslice_backward_3") :
    Safety.traceSafeList (model rest) b (widthCandidate95 rows).surfaceBody s := by
  simp [widthCandidate95,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate95 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_3" ∨ rows ≤ i) :
    (runCandidate95 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate95]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_3" _ _ r i outside

#axiomsClean safeCandidate95
#axiomsClean frameCandidate95

theorem values95 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤262144)
    (same0 : ∀ off, off<131072 → s.mem "vbmm_10" off=t.mem "candidate_vbmm_10" off)
    (j : Fin rows) :
    (runOriginal95 rest rows s).val.mem "vslice_backward_3" j.val =
      (runCandidate95 rest rows t).val.mem "candidate_vslice_backward_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal95,runCandidate95]
  rw [PointwiseScratch.dense_at rows "vslice_backward_3" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values95

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written95 : RegionPair := ⟨"vslice_backward_3","candidate_vslice_backward_3",262144⟩

attribute [local irreducible] runOriginal95 runCandidate95 in
theorem pairedAt95 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 262144) (cap_vbmm_10 : 131072 ≤ limits "vbmm_10") (cap_candidate_vbmm_10 : 131072 ≤ limits "candidate_vbmm_10") (cap_vslice_backward_3 : 262144 ≤ limits "vslice_backward_3") (cap_candidate_vslice_backward_3 : 262144 ≤ limits "candidate_vslice_backward_3") (same0 : ∀ off, off < 131072 → s.mem "vbmm_10" off = t.mem "candidate_vbmm_10" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal95 rows).surfaceBody (widthCandidate95 rows).surfaceBody
      ⟨"vslice_backward_3","candidate_vslice_backward_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal95 rest rows s limits cap_vbmm_10 fit (fit.trans cap_vslice_backward_3)
  have rightSafe := safeCandidate95 rest rows t limits cap_candidate_vbmm_10 fit (fit.trans cap_candidate_vslice_backward_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal95 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate95 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_3" i=b.mem "candidate_vslice_backward_3" i
    rw [ha,hb]
    exact values95 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal95 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate95 rest rows t r i outside

theorem pairedStage95 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_10 : 131072 ≤ limits "vbmm_10") (cap_candidate_vbmm_10 : 131072 ≤ limits "candidate_vbmm_10") (cap_vslice_backward_3 : 262144 ≤ limits "vslice_backward_3") (cap_candidate_vslice_backward_3 : 262144 ≤ limits "candidate_vslice_backward_3") (same0 : ∀ off, off < 131072 → s.mem "vbmm_10" off = t.mem "candidate_vbmm_10" off) :
    ∃ a b, StageResult (model rest) limits original95.surfaceBody candidate95.surfaceBody written95 s t a b := by
  simpa only [widthOriginal95_exact,widthCandidate95_exact,written95] using
    pairedAt95 rest limits s t 262144 (Nat.le_refl _) cap_vbmm_10 cap_candidate_vbmm_10 cap_vslice_backward_3 cap_candidate_vslice_backward_3 same0

#axiomsClean pairedAt95

#axiomsClean pairedStage95
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
