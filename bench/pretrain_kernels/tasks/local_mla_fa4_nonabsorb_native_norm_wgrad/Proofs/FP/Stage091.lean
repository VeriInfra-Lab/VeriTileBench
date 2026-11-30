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

def widthOriginal91 (rows : Nat) : ComputeKernel :=
  let vbmm_9_ptr : RegionName := "vbmm_9"
  let vslice_backward_2_ptr : RegionName := "vslice_backward_2"
  triton {
    r91_z = tl.arange($(rows))
    r91_value = tl.where(((((r91_z / $(1024)) % $(256)) >= $(0)) & (((r91_z / $(1024)) % $(256)) < $(128)) & ((((r91_z / $(1024)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(vbmm_9_ptr) + ((((((((r91_z / $(128)) % $(8)) * $(16384)) + ((((r91_z / $(1024)) % $(256)) - $(0)) * $(128)) + (r91_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r91_z / $(128)) % $(8)) * $(128)) + (((r91_z / $(1024)) % $(256)) - $(0))) % $(128)) * $(128)) + (r91_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r91_value = r91_value.to(tl.bfloat16)
    r91_value = tl.broadcast_to(r91_value, [$(rows)])
    tl.store($(vslice_backward_2_ptr) + r91_z, r91_value)
  }

theorem widthOriginal91_exact : widthOriginal91 262144=original91 := rfl

def runOriginal91 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal91 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal91 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vbmm_9") (fit : rows≤262144) (out : rows≤b "vslice_backward_2") :
    Safety.traceSafeList (model rest) b (widthOriginal91 rows).surfaceBody s := by
  simp [widthOriginal91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal91 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_2" ∨ rows ≤ i) :
    (runOriginal91 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal91]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_2" _ _ r i outside

#axiomsClean safeOriginal91
#axiomsClean frameOriginal91

def widthCandidate91 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_9_ptr : RegionName := "candidate_vbmm_9"
  let candidate_vslice_backward_2_ptr : RegionName := "candidate_vslice_backward_2"
  triton {
    r91_z = tl.arange($(rows))
    r91_value = tl.where(((((r91_z / $(1024)) % $(256)) >= $(0)) & (((r91_z / $(1024)) % $(256)) < $(128)) & ((((r91_z / $(1024)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vbmm_9_ptr) + ((((((((r91_z / $(128)) % $(8)) * $(16384)) + ((((r91_z / $(1024)) % $(256)) - $(0)) * $(128)) + (r91_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r91_z / $(128)) % $(8)) * $(128)) + (((r91_z / $(1024)) % $(256)) - $(0))) % $(128)) * $(128)) + (r91_z % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r91_value = r91_value.to(tl.bfloat16)
    r91_value = tl.broadcast_to(r91_value, [$(rows)])
    tl.store($(candidate_vslice_backward_2_ptr) + r91_z, r91_value)
  }

theorem widthCandidate91_exact : widthCandidate91 262144=candidate91 := rfl

def runCandidate91 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate91 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate91 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vbmm_9") (fit : rows≤262144) (out : rows≤b "candidate_vslice_backward_2") :
    Safety.traceSafeList (model rest) b (widthCandidate91 rows).surfaceBody s := by
  simp [widthCandidate91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate91 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_2" ∨ rows ≤ i) :
    (runCandidate91 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate91]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_2" _ _ r i outside

#axiomsClean safeCandidate91
#axiomsClean frameCandidate91

theorem values91 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤262144)
    (same0 : ∀ off, off<131072 → s.mem "vbmm_9" off=t.mem "candidate_vbmm_9" off)
    (j : Fin rows) :
    (runOriginal91 rest rows s).val.mem "vslice_backward_2" j.val =
      (runCandidate91 rest rows t).val.mem "candidate_vslice_backward_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal91,runCandidate91]
  rw [PointwiseScratch.dense_at rows "vslice_backward_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values91

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written91 : RegionPair := ⟨"vslice_backward_2","candidate_vslice_backward_2",262144⟩

attribute [local irreducible] runOriginal91 runCandidate91 in
theorem pairedAt91 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 262144) (cap_vbmm_9 : 131072 ≤ limits "vbmm_9") (cap_candidate_vbmm_9 : 131072 ≤ limits "candidate_vbmm_9") (cap_vslice_backward_2 : 262144 ≤ limits "vslice_backward_2") (cap_candidate_vslice_backward_2 : 262144 ≤ limits "candidate_vslice_backward_2") (same0 : ∀ off, off < 131072 → s.mem "vbmm_9" off = t.mem "candidate_vbmm_9" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal91 rows).surfaceBody (widthCandidate91 rows).surfaceBody
      ⟨"vslice_backward_2","candidate_vslice_backward_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal91 rest rows s limits cap_vbmm_9 fit (fit.trans cap_vslice_backward_2)
  have rightSafe := safeCandidate91 rest rows t limits cap_candidate_vbmm_9 fit (fit.trans cap_candidate_vslice_backward_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal91 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate91 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_2" i=b.mem "candidate_vslice_backward_2" i
    rw [ha,hb]
    exact values91 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal91 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate91 rest rows t r i outside

theorem pairedStage91 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_9 : 131072 ≤ limits "vbmm_9") (cap_candidate_vbmm_9 : 131072 ≤ limits "candidate_vbmm_9") (cap_vslice_backward_2 : 262144 ≤ limits "vslice_backward_2") (cap_candidate_vslice_backward_2 : 262144 ≤ limits "candidate_vslice_backward_2") (same0 : ∀ off, off < 131072 → s.mem "vbmm_9" off = t.mem "candidate_vbmm_9" off) :
    ∃ a b, StageResult (model rest) limits original91.surfaceBody candidate91.surfaceBody written91 s t a b := by
  simpa only [widthOriginal91_exact,widthCandidate91_exact,written91] using
    pairedAt91 rest limits s t 262144 (Nat.le_refl _) cap_vbmm_9 cap_candidate_vbmm_9 cap_vslice_backward_2 cap_candidate_vslice_backward_2 same0

#axiomsClean pairedAt91

#axiomsClean pairedStage91
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
