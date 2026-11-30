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

def widthOriginal81 (rows : Nat) : ComputeKernel :=
  let vbmm_6_ptr : RegionName := "vbmm_6"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  triton {
    r81_z = tl.arange($(rows))
    r81_value = tl.where(((((r81_z / $(1024)) % $(256)) >= $(128)) & (((r81_z / $(1024)) % $(256)) < $(256)) & ((((r81_z / $(1024)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(vbmm_6_ptr) + ((((((((r81_z / $(128)) % $(8)) * $(16384)) + ((((r81_z / $(1024)) % $(256)) - $(128)) * $(128)) + (r81_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r81_z / $(128)) % $(8)) * $(128)) + (((r81_z / $(1024)) % $(256)) - $(128))) % $(128)) * $(128)) + (r81_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r81_value = r81_value.to(tl.bfloat16)
    r81_value = tl.broadcast_to(r81_value, [$(rows)])
    tl.store($(vslice_backward_ptr) + r81_z, r81_value)
  }

theorem widthOriginal81_exact : widthOriginal81 262144=original81 := rfl

def runOriginal81 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal81 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal81 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vbmm_6") (fit : rows≤262144) (out : rows≤b "vslice_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal81 rows).surfaceBody s := by
  simp [widthOriginal81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal81 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward" ∨ rows ≤ i) :
    (runOriginal81 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal81]
  exact DenseRoundtrip.dense_frame rows "vslice_backward" _ _ r i outside

#axiomsClean safeOriginal81
#axiomsClean frameOriginal81

def widthCandidate81 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_6_ptr : RegionName := "candidate_vbmm_6"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  triton {
    r81_z = tl.arange($(rows))
    r81_value = tl.where(((((r81_z / $(1024)) % $(256)) >= $(128)) & (((r81_z / $(1024)) % $(256)) < $(256)) & ((((r81_z / $(1024)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(candidate_vbmm_6_ptr) + ((((((((r81_z / $(128)) % $(8)) * $(16384)) + ((((r81_z / $(1024)) % $(256)) - $(128)) * $(128)) + (r81_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r81_z / $(128)) % $(8)) * $(128)) + (((r81_z / $(1024)) % $(256)) - $(128))) % $(128)) * $(128)) + (r81_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r81_value = r81_value.to(tl.bfloat16)
    r81_value = tl.broadcast_to(r81_value, [$(rows)])
    tl.store($(candidate_vslice_backward_ptr) + r81_z, r81_value)
  }

theorem widthCandidate81_exact : widthCandidate81 262144=candidate81 := rfl

def runCandidate81 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate81 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate81 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vbmm_6") (fit : rows≤262144) (out : rows≤b "candidate_vslice_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate81 rows).surfaceBody s := by
  simp [widthCandidate81,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate81 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward" ∨ rows ≤ i) :
    (runCandidate81 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate81]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward" _ _ r i outside

#axiomsClean safeCandidate81
#axiomsClean frameCandidate81

theorem values81 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤262144)
    (same0 : ∀ off, off<131072 → s.mem "vbmm_6" off=t.mem "candidate_vbmm_6" off)
    (j : Fin rows) :
    (runOriginal81 rest rows s).val.mem "vslice_backward" j.val =
      (runCandidate81 rest rows t).val.mem "candidate_vslice_backward" j.val := by
  have inside := j.isLt
  simp only [runOriginal81,runCandidate81]
  rw [PointwiseScratch.dense_at rows "vslice_backward" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values81

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written81 : RegionPair := ⟨"vslice_backward","candidate_vslice_backward",262144⟩

attribute [local irreducible] runOriginal81 runCandidate81 in
theorem pairedAt81 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 262144) (cap_vbmm_6 : 131072 ≤ limits "vbmm_6") (cap_candidate_vbmm_6 : 131072 ≤ limits "candidate_vbmm_6") (cap_vslice_backward : 262144 ≤ limits "vslice_backward") (cap_candidate_vslice_backward : 262144 ≤ limits "candidate_vslice_backward") (same0 : ∀ off, off < 131072 → s.mem "vbmm_6" off = t.mem "candidate_vbmm_6" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal81 rows).surfaceBody (widthCandidate81 rows).surfaceBody
      ⟨"vslice_backward","candidate_vslice_backward",rows⟩ s t a b := by
  have leftSafe := safeOriginal81 rest rows s limits cap_vbmm_6 fit (fit.trans cap_vslice_backward)
  have rightSafe := safeCandidate81 rest rows t limits cap_candidate_vbmm_6 fit (fit.trans cap_candidate_vslice_backward)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal81 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate81 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward" i=b.mem "candidate_vslice_backward" i
    rw [ha,hb]
    exact values81 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal81 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate81 rest rows t r i outside

theorem pairedStage81 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_6 : 131072 ≤ limits "vbmm_6") (cap_candidate_vbmm_6 : 131072 ≤ limits "candidate_vbmm_6") (cap_vslice_backward : 262144 ≤ limits "vslice_backward") (cap_candidate_vslice_backward : 262144 ≤ limits "candidate_vslice_backward") (same0 : ∀ off, off < 131072 → s.mem "vbmm_6" off = t.mem "candidate_vbmm_6" off) :
    ∃ a b, StageResult (model rest) limits original81.surfaceBody candidate81.surfaceBody written81 s t a b := by
  simpa only [widthOriginal81_exact,widthCandidate81_exact,written81] using
    pairedAt81 rest limits s t 262144 (Nat.le_refl _) cap_vbmm_6 cap_candidate_vbmm_6 cap_vslice_backward cap_candidate_vslice_backward same0

#axiomsClean pairedAt81

#axiomsClean pairedStage81
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
