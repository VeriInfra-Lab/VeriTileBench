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

def widthOriginal98 (rows : Nat) : ComputeKernel :=
  let vbmm_12_ptr : RegionName := "vbmm_12"
  let vbmm_13_ptr : RegionName := "vbmm_13"
  let vadd_10_ptr : RegionName := "vadd_10"
  triton {
    r98_z = tl.arange($(rows))
    r98_value = (tl.load($(vbmm_12_ptr) + ((((r98_z / $(256)) % $(256)) * $(256)) + (r98_z % $(256))), dtype=tl.bfloat16) + tl.load($(vbmm_13_ptr) + ((((r98_z / $(256)) % $(256)) * $(256)) + (r98_z % $(256))), dtype=tl.bfloat16))
    r98_value = r98_value.to(tl.bfloat16)
    r98_value = tl.broadcast_to(r98_value, [$(rows)])
    tl.store($(vadd_10_ptr) + r98_z, r98_value)
  }

theorem widthOriginal98_exact : widthOriginal98 65536=original98 := rfl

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
    (lower0 : 65536≤b "vbmm_12") (lower1 : 65536≤b "vbmm_13") (fit : rows≤65536) (out : rows≤b "vadd_10") :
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal98 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_10" ∨ rows ≤ i) :
    (runOriginal98 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal98]
  exact DenseRoundtrip.dense_frame rows "vadd_10" _ _ r i outside

#axiomsClean safeOriginal98
#axiomsClean frameOriginal98

def widthCandidate98 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_12_ptr : RegionName := "candidate_vbmm_12"
  let candidate_vbmm_13_ptr : RegionName := "candidate_vbmm_13"
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  triton {
    r98_z = tl.arange($(rows))
    r98_value = (tl.load($(candidate_vbmm_12_ptr) + ((((r98_z / $(256)) % $(256)) * $(256)) + (r98_z % $(256))), dtype=tl.bfloat16) + tl.load($(candidate_vbmm_13_ptr) + ((((r98_z / $(256)) % $(256)) * $(256)) + (r98_z % $(256))), dtype=tl.bfloat16))
    r98_value = r98_value.to(tl.bfloat16)
    r98_value = tl.broadcast_to(r98_value, [$(rows)])
    tl.store($(candidate_vadd_10_ptr) + r98_z, r98_value)
  }

theorem widthCandidate98_exact : widthCandidate98 65536=candidate98 := rfl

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
    (lower0 : 65536≤b "candidate_vbmm_12") (lower1 : 65536≤b "candidate_vbmm_13") (fit : rows≤65536) (out : rows≤b "candidate_vadd_10") :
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate98 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_10" ∨ rows ≤ i) :
    (runCandidate98 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate98]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_10" _ _ r i outside

#axiomsClean safeCandidate98
#axiomsClean frameCandidate98

theorem values98 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vbmm_12" off=t.mem "candidate_vbmm_12" off) (same1 : ∀ off, off<65536 → s.mem "vbmm_13" off=t.mem "candidate_vbmm_13" off)
    (j : Fin rows) :
    (runOriginal98 rest rows s).val.mem "vadd_10" j.val =
      (runCandidate98 rest rows t).val.mem "candidate_vadd_10" j.val := by
  have inside := j.isLt
  simp only [runOriginal98,runCandidate98]
  rw [PointwiseScratch.dense_at rows "vadd_10" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_10" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values98

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written98 : RegionPair := ⟨"vadd_10","candidate_vadd_10",65536⟩

attribute [local irreducible] runOriginal98 runCandidate98 in
theorem pairedAt98 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vbmm_12 : 65536 ≤ limits "vbmm_12") (cap_vbmm_13 : 65536 ≤ limits "vbmm_13") (cap_candidate_vbmm_12 : 65536 ≤ limits "candidate_vbmm_12") (cap_candidate_vbmm_13 : 65536 ≤ limits "candidate_vbmm_13") (cap_vadd_10 : 65536 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 65536 ≤ limits "candidate_vadd_10") (same0 : ∀ off, off < 65536 → s.mem "vbmm_12" off = t.mem "candidate_vbmm_12" off) (same1 : ∀ off, off < 65536 → s.mem "vbmm_13" off = t.mem "candidate_vbmm_13" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal98 rows).surfaceBody (widthCandidate98 rows).surfaceBody
      ⟨"vadd_10","candidate_vadd_10",rows⟩ s t a b := by
  have leftSafe := safeOriginal98 rest rows s limits cap_vbmm_12 cap_vbmm_13 fit (fit.trans cap_vadd_10)
  have rightSafe := safeCandidate98 rest rows t limits cap_candidate_vbmm_12 cap_candidate_vbmm_13 fit (fit.trans cap_candidate_vadd_10)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal98 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate98 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_10" i=b.mem "candidate_vadd_10" i
    rw [ha,hb]
    exact values98 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal98 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate98 rest rows t r i outside

theorem pairedStage98 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_12 : 65536 ≤ limits "vbmm_12") (cap_vbmm_13 : 65536 ≤ limits "vbmm_13") (cap_candidate_vbmm_12 : 65536 ≤ limits "candidate_vbmm_12") (cap_candidate_vbmm_13 : 65536 ≤ limits "candidate_vbmm_13") (cap_vadd_10 : 65536 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 65536 ≤ limits "candidate_vadd_10") (same0 : ∀ off, off < 65536 → s.mem "vbmm_12" off = t.mem "candidate_vbmm_12" off) (same1 : ∀ off, off < 65536 → s.mem "vbmm_13" off = t.mem "candidate_vbmm_13" off) :
    ∃ a b, StageResult (model rest) limits original98.surfaceBody candidate98.surfaceBody written98 s t a b := by
  simpa only [widthOriginal98_exact,widthCandidate98_exact,written98] using
    pairedAt98 rest limits s t 65536 (Nat.le_refl _) cap_vbmm_12 cap_vbmm_13 cap_candidate_vbmm_12 cap_candidate_vbmm_13 cap_vadd_10 cap_candidate_vadd_10 same0 same1

#axiomsClean pairedAt98

#axiomsClean pairedStage98
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
