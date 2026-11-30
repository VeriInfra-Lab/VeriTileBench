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

def widthOriginal106 (rows : Nat) : ComputeKernel :=
  let vbmm_14_ptr : RegionName := "vbmm_14"
  let vbmm_15_ptr : RegionName := "vbmm_15"
  let vadd_11_ptr : RegionName := "vadd_11"
  triton {
    r106_z = tl.arange($(rows))
    r106_value = (tl.load($(vbmm_14_ptr) + ((((r106_z / $(256)) % $(256)) * $(256)) + (r106_z % $(256))), dtype=tl.bfloat16) + tl.load($(vbmm_15_ptr) + ((((r106_z / $(256)) % $(256)) * $(256)) + (r106_z % $(256))), dtype=tl.bfloat16))
    r106_value = r106_value.to(tl.bfloat16)
    r106_value = tl.broadcast_to(r106_value, [$(rows)])
    tl.store($(vadd_11_ptr) + r106_z, r106_value)
  }

theorem widthOriginal106_exact : widthOriginal106 65536=original106 := rfl

def runOriginal106 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal106 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal106,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal106 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vbmm_14") (lower1 : 65536≤b "vbmm_15") (fit : rows≤65536) (out : rows≤b "vadd_11") :
    Safety.traceSafeList (model rest) b (widthOriginal106 rows).surfaceBody s := by
  simp [widthOriginal106,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal106 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_11" ∨ rows ≤ i) :
    (runOriginal106 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal106]
  exact DenseRoundtrip.dense_frame rows "vadd_11" _ _ r i outside

#axiomsClean safeOriginal106
#axiomsClean frameOriginal106

def widthCandidate106 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_14_ptr : RegionName := "candidate_vbmm_14"
  let candidate_vbmm_15_ptr : RegionName := "candidate_vbmm_15"
  let candidate_vadd_11_ptr : RegionName := "candidate_vadd_11"
  triton {
    r106_z = tl.arange($(rows))
    r106_value = (tl.load($(candidate_vbmm_14_ptr) + ((((r106_z / $(256)) % $(256)) * $(256)) + (r106_z % $(256))), dtype=tl.bfloat16) + tl.load($(candidate_vbmm_15_ptr) + ((((r106_z / $(256)) % $(256)) * $(256)) + (r106_z % $(256))), dtype=tl.bfloat16))
    r106_value = r106_value.to(tl.bfloat16)
    r106_value = tl.broadcast_to(r106_value, [$(rows)])
    tl.store($(candidate_vadd_11_ptr) + r106_z, r106_value)
  }

theorem widthCandidate106_exact : widthCandidate106 65536=candidate106 := rfl

def runCandidate106 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate106 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate106,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate106 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vbmm_14") (lower1 : 65536≤b "candidate_vbmm_15") (fit : rows≤65536) (out : rows≤b "candidate_vadd_11") :
    Safety.traceSafeList (model rest) b (widthCandidate106 rows).surfaceBody s := by
  simp [widthCandidate106,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate106 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_11" ∨ rows ≤ i) :
    (runCandidate106 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate106]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_11" _ _ r i outside

#axiomsClean safeCandidate106
#axiomsClean frameCandidate106

theorem values106 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vbmm_14" off=t.mem "candidate_vbmm_14" off) (same1 : ∀ off, off<65536 → s.mem "vbmm_15" off=t.mem "candidate_vbmm_15" off)
    (j : Fin rows) :
    (runOriginal106 rest rows s).val.mem "vadd_11" j.val =
      (runCandidate106 rest rows t).val.mem "candidate_vadd_11" j.val := by
  have inside := j.isLt
  simp only [runOriginal106,runCandidate106]
  rw [PointwiseScratch.dense_at rows "vadd_11" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_11" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values106

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written106 : RegionPair := ⟨"vadd_11","candidate_vadd_11",65536⟩

attribute [local irreducible] runOriginal106 runCandidate106 in
theorem pairedAt106 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vbmm_14 : 65536 ≤ limits "vbmm_14") (cap_vbmm_15 : 65536 ≤ limits "vbmm_15") (cap_candidate_vbmm_14 : 65536 ≤ limits "candidate_vbmm_14") (cap_candidate_vbmm_15 : 65536 ≤ limits "candidate_vbmm_15") (cap_vadd_11 : 65536 ≤ limits "vadd_11") (cap_candidate_vadd_11 : 65536 ≤ limits "candidate_vadd_11") (same0 : ∀ off, off < 65536 → s.mem "vbmm_14" off = t.mem "candidate_vbmm_14" off) (same1 : ∀ off, off < 65536 → s.mem "vbmm_15" off = t.mem "candidate_vbmm_15" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal106 rows).surfaceBody (widthCandidate106 rows).surfaceBody
      ⟨"vadd_11","candidate_vadd_11",rows⟩ s t a b := by
  have leftSafe := safeOriginal106 rest rows s limits cap_vbmm_14 cap_vbmm_15 fit (fit.trans cap_vadd_11)
  have rightSafe := safeCandidate106 rest rows t limits cap_candidate_vbmm_14 cap_candidate_vbmm_15 fit (fit.trans cap_candidate_vadd_11)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal106 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate106 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_11" i=b.mem "candidate_vadd_11" i
    rw [ha,hb]
    exact values106 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal106 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate106 rest rows t r i outside

theorem pairedStage106 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_14 : 65536 ≤ limits "vbmm_14") (cap_vbmm_15 : 65536 ≤ limits "vbmm_15") (cap_candidate_vbmm_14 : 65536 ≤ limits "candidate_vbmm_14") (cap_candidate_vbmm_15 : 65536 ≤ limits "candidate_vbmm_15") (cap_vadd_11 : 65536 ≤ limits "vadd_11") (cap_candidate_vadd_11 : 65536 ≤ limits "candidate_vadd_11") (same0 : ∀ off, off < 65536 → s.mem "vbmm_14" off = t.mem "candidate_vbmm_14" off) (same1 : ∀ off, off < 65536 → s.mem "vbmm_15" off = t.mem "candidate_vbmm_15" off) :
    ∃ a b, StageResult (model rest) limits original106.surfaceBody candidate106.surfaceBody written106 s t a b := by
  simpa only [widthOriginal106_exact,widthCandidate106_exact,written106] using
    pairedAt106 rest limits s t 65536 (Nat.le_refl _) cap_vbmm_14 cap_vbmm_15 cap_candidate_vbmm_14 cap_candidate_vbmm_15 cap_vadd_11 cap_candidate_vadd_11 same0 same1

#axiomsClean pairedAt106

#axiomsClean pairedStage106
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
