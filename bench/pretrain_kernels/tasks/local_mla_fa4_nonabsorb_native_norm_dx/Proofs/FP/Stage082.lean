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

def widthOriginal82 (rows : Nat) : ComputeKernel :=
  let vbmm_6_ptr : RegionName := "vbmm_6"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  triton {
    r82_z = tl.arange($(rows))
    r82_value = tl.where(((((r82_z / $(1024)) % $(256)) >= $(128)) & (((r82_z / $(1024)) % $(256)) < $(256)) & ((((r82_z / $(1024)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(vbmm_6_ptr) + ((((((((r82_z / $(128)) % $(8)) * $(16384)) + ((((r82_z / $(1024)) % $(256)) - $(128)) * $(128)) + (r82_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r82_z / $(128)) % $(8)) * $(128)) + (((r82_z / $(1024)) % $(256)) - $(128))) % $(128)) * $(128)) + (r82_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r82_value = r82_value.to(tl.bfloat16)
    r82_value = tl.broadcast_to(r82_value, [$(rows)])
    tl.store($(vslice_backward_ptr) + r82_z, r82_value)
  }

theorem widthOriginal82_exact : widthOriginal82 262144=original82 := rfl

def runOriginal82 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal82 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal82 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vbmm_6") (fit : rows≤262144) (out : rows≤b "vslice_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal82 rows).surfaceBody s := by
  simp [widthOriginal82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal82 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward" ∨ rows ≤ i) :
    (runOriginal82 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal82]
  exact DenseRoundtrip.dense_frame rows "vslice_backward" _ _ r i outside

#axiomsClean safeOriginal82
#axiomsClean frameOriginal82

def widthCandidate82 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  triton {
    r82_z = tl.arange($(rows))
    r82_value = tl.where(((((r82_z / $(1024)) % $(256)) >= $(128)) & (((r82_z / $(1024)) % $(256)) < $(256)) & ((((r82_z / $(1024)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(candidate_vbmm_6_ptr) + ((((((((r82_z / $(128)) % $(8)) * $(16384)) + ((((r82_z / $(1024)) % $(256)) - $(128)) * $(128)) + (r82_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r82_z / $(128)) % $(8)) * $(128)) + (((r82_z / $(1024)) % $(256)) - $(128))) % $(128)) * $(128)) + (r82_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r82_value = r82_value.to(tl.bfloat16)
    r82_value = tl.broadcast_to(r82_value, [$(rows)])
    tl.store($(candidate_vslice_backward_ptr) + r82_z, r82_value)
  }

theorem widthCandidate82_exact : widthCandidate82 262144=candidate82 := rfl

def runCandidate82 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate82 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate82 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vbmm_6") (fit : rows≤262144) (out : rows≤b "candidate_vslice_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate82 rows).surfaceBody s := by
  simp [widthCandidate82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate82 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward" ∨ rows ≤ i) :
    (runCandidate82 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate82]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward" _ _ r i outside

#axiomsClean safeCandidate82
#axiomsClean frameCandidate82

theorem values82 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤262144)
    (same0 : ∀ off, off<131072 → s.mem "vbmm_6" off=t.mem "candidate_vbmm_6" off)
    (j : Fin rows) :
    (runOriginal82 rest rows s).val.mem "vslice_backward" j.val =
      (runCandidate82 rest rows t).val.mem "candidate_vslice_backward" j.val := by
  have inside := j.isLt
  simp only [runOriginal82,runCandidate82]
  rw [PointwiseScratch.dense_at rows "vslice_backward" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values82

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written82 : RegionPair := ⟨"vslice_backward","candidate_vslice_backward",262144⟩

attribute [local irreducible] runOriginal82 runCandidate82 in
theorem pairedAt82 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 262144) (cap_vbmm_6 : 131072 ≤ limits "vbmm_6") (cap_candidate_vbmm_6 : 131072 ≤ limits "candidate_vbmm_6") (cap_vslice_backward : 262144 ≤ limits "vslice_backward") (cap_candidate_vslice_backward : 262144 ≤ limits "candidate_vslice_backward") (same0 : ∀ off, off < 131072 → s.mem "vbmm_6" off = t.mem "candidate_vbmm_6" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal82 rows).surfaceBody (widthCandidate82 rows).surfaceBody
      ⟨"vslice_backward","candidate_vslice_backward",rows⟩ s t a b := by
  have leftSafe := safeOriginal82 rest rows s limits cap_vbmm_6 fit (fit.trans cap_vslice_backward)
  have rightSafe := safeCandidate82 rest rows t limits cap_candidate_vbmm_6 fit (fit.trans cap_candidate_vslice_backward)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal82 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate82 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward" i=b.mem "candidate_vslice_backward" i
    rw [ha,hb]
    exact values82 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal82 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate82 rest rows t r i outside

theorem pairedStage82 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_6 : 131072 ≤ limits "vbmm_6") (cap_candidate_vbmm_6 : 131072 ≤ limits "candidate_vbmm_6") (cap_vslice_backward : 262144 ≤ limits "vslice_backward") (cap_candidate_vslice_backward : 262144 ≤ limits "candidate_vslice_backward") (same0 : ∀ off, off < 131072 → s.mem "vbmm_6" off = t.mem "candidate_vbmm_6" off) :
    ∃ a b, StageResult (model rest) limits original82.surfaceBody candidate82.surfaceBody written82 s t a b := by
  simpa only [widthOriginal82_exact,widthCandidate82_exact,written82] using
    pairedAt82 rest limits s t 262144 (Nat.le_refl _) cap_vbmm_6 cap_candidate_vbmm_6 cap_vslice_backward cap_candidate_vslice_backward same0

#axiomsClean pairedAt82

#axiomsClean pairedStage82
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
