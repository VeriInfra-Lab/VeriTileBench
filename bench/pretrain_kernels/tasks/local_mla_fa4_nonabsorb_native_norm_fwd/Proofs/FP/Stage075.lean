import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal75 (rows : Nat) : ComputeKernel :=
  let vbmm_3_ptr : RegionName := "vbmm_3"
  let vbmm_5_ptr : RegionName := "vbmm_5"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r75_z = tl.arange($(rows))
    r75_value = tl.where(((r75_z / $(1024)) % $(256)) < $(128), tl.load($(vbmm_3_ptr) + ((((((((r75_z / $(128)) % $(8)) * $(16384)) + ((((r75_z / $(1024)) % $(256)) - $(0)) * $(128)) + (r75_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r75_z / $(128)) % $(8)) * $(128)) + (((r75_z / $(1024)) % $(256)) - $(0))) % $(128)) * $(128)) + (r75_z % $(128))), dtype=tl.bfloat16), tl.load($(vbmm_5_ptr) + ((((((((r75_z / $(128)) % $(8)) * $(16384)) + ((((r75_z / $(1024)) % $(256)) - $(128)) * $(128)) + (r75_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r75_z / $(128)) % $(8)) * $(128)) + (((r75_z / $(1024)) % $(256)) - $(128))) % $(128)) * $(128)) + (r75_z % $(128))), dtype=tl.bfloat16))
    r75_value = r75_value.to(tl.bfloat16)
    r75_value = tl.broadcast_to(r75_value, [$(rows)])
    tl.store($(vcat_4_ptr) + r75_z, r75_value)
  }

theorem widthOriginal75_exact : widthOriginal75 262144=original75 := rfl

def runOriginal75 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal75 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal75 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vbmm_3") (lower1 : 131072≤b "vbmm_5") (fit : rows≤262144) (out : rows≤b "vcat_4") :
    Safety.traceSafeList (model rest) b (widthOriginal75 rows).surfaceBody s := by
  simp [widthOriginal75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal75 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_4" ∨ rows ≤ i) :
    (runOriginal75 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal75]
  exact DenseRoundtrip.dense_frame rows "vcat_4" _ _ r i outside

#axiomsClean safeOriginal75
#axiomsClean frameOriginal75

def widthCandidate75 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vbmm_5_ptr : RegionName := "candidate_vbmm_5"
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  triton {
    r75_z = tl.arange($(rows))
    r75_value = tl.where(((r75_z / $(1024)) % $(256)) < $(128), tl.load($(candidate_vbmm_3_ptr) + ((((((((r75_z / $(128)) % $(8)) * $(16384)) + ((((r75_z / $(1024)) % $(256)) - $(0)) * $(128)) + (r75_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r75_z / $(128)) % $(8)) * $(128)) + (((r75_z / $(1024)) % $(256)) - $(0))) % $(128)) * $(128)) + (r75_z % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vbmm_5_ptr) + ((((((((r75_z / $(128)) % $(8)) * $(16384)) + ((((r75_z / $(1024)) % $(256)) - $(128)) * $(128)) + (r75_z % $(128))) / $(16384)) % $(8)) * $(16384)) + ((((((r75_z / $(128)) % $(8)) * $(128)) + (((r75_z / $(1024)) % $(256)) - $(128))) % $(128)) * $(128)) + (r75_z % $(128))), dtype=tl.bfloat16))
    r75_value = r75_value.to(tl.bfloat16)
    r75_value = tl.broadcast_to(r75_value, [$(rows)])
    tl.store($(candidate_vcat_4_ptr) + r75_z, r75_value)
  }

theorem widthCandidate75_exact : widthCandidate75 262144=candidate75 := rfl

def runCandidate75 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate75 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate75 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vbmm_3") (lower1 : 131072≤b "candidate_vbmm_5") (fit : rows≤262144) (out : rows≤b "candidate_vcat_4") :
    Safety.traceSafeList (model rest) b (widthCandidate75 rows).surfaceBody s := by
  simp [widthCandidate75,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate75 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_4" ∨ rows ≤ i) :
    (runCandidate75 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate75]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_4" _ _ r i outside

#axiomsClean safeCandidate75
#axiomsClean frameCandidate75

theorem values75 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤262144)
    (same0 : ∀ off, off<131072 → s.mem "vbmm_3" off=t.mem "candidate_vbmm_3" off) (same1 : ∀ off, off<131072 → s.mem "vbmm_5" off=t.mem "candidate_vbmm_5" off)
    (j : Fin rows) :
    (runOriginal75 rest rows s).val.mem "vcat_4" j.val =
      (runCandidate75 rest rows t).val.mem "candidate_vcat_4" j.val := by
  have inside := j.isLt
  simp only [runOriginal75,runCandidate75]
  rw [PointwiseScratch.dense_at rows "vcat_4" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vcat_4" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values75

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written75 : RegionPair := ⟨"vcat_4","candidate_vcat_4",262144⟩

attribute [local irreducible] runOriginal75 runCandidate75 in
theorem pairedAt75 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 262144) (cap_vbmm_3 : 131072 ≤ limits "vbmm_3") (cap_vbmm_5 : 131072 ≤ limits "vbmm_5") (cap_candidate_vbmm_3 : 131072 ≤ limits "candidate_vbmm_3") (cap_candidate_vbmm_5 : 131072 ≤ limits "candidate_vbmm_5") (cap_vcat_4 : 262144 ≤ limits "vcat_4") (cap_candidate_vcat_4 : 262144 ≤ limits "candidate_vcat_4") (same0 : ∀ off, off < 131072 → s.mem "vbmm_3" off = t.mem "candidate_vbmm_3" off) (same1 : ∀ off, off < 131072 → s.mem "vbmm_5" off = t.mem "candidate_vbmm_5" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal75 rows).surfaceBody (widthCandidate75 rows).surfaceBody
      ⟨"vcat_4","candidate_vcat_4",rows⟩ s t a b := by
  have leftSafe := safeOriginal75 rest rows s limits cap_vbmm_3 cap_vbmm_5 fit (fit.trans cap_vcat_4)
  have rightSafe := safeCandidate75 rest rows t limits cap_candidate_vbmm_3 cap_candidate_vbmm_5 fit (fit.trans cap_candidate_vcat_4)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal75 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate75 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vcat_4" i=b.mem "candidate_vcat_4" i
    rw [ha,hb]
    exact values75 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal75 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate75 rest rows t r i outside

theorem pairedStage75 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_3 : 131072 ≤ limits "vbmm_3") (cap_vbmm_5 : 131072 ≤ limits "vbmm_5") (cap_candidate_vbmm_3 : 131072 ≤ limits "candidate_vbmm_3") (cap_candidate_vbmm_5 : 131072 ≤ limits "candidate_vbmm_5") (cap_vcat_4 : 262144 ≤ limits "vcat_4") (cap_candidate_vcat_4 : 262144 ≤ limits "candidate_vcat_4") (same0 : ∀ off, off < 131072 → s.mem "vbmm_3" off = t.mem "candidate_vbmm_3" off) (same1 : ∀ off, off < 131072 → s.mem "vbmm_5" off = t.mem "candidate_vbmm_5" off) :
    ∃ a b, StageResult (model rest) limits original75.surfaceBody candidate75.surfaceBody written75 s t a b := by
  simpa only [widthOriginal75_exact,widthCandidate75_exact,written75] using
    pairedAt75 rest limits s t 262144 (Nat.le_refl _) cap_vbmm_3 cap_vbmm_5 cap_candidate_vbmm_3 cap_candidate_vbmm_5 cap_vcat_4 cap_candidate_vcat_4 same0 same1

#axiomsClean pairedAt75

#axiomsClean pairedStage75
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
