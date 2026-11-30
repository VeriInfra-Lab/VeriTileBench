import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal29 (rows : Nat) : ComputeKernel :=
  let vadd_3_ptr : RegionName := "vadd_3"
  let vmul_11_ptr : RegionName := "vmul_11"
  let vadd_4_ptr : RegionName := "vadd_4"
  triton {
    r29_z = tl.arange($(rows))
    r29_value = (tl.load($(vadd_3_ptr) + ((((r29_z / $(67108864)) % $(2)) * $(67108864)) + (((r29_z / $(16384)) % $(4096)) * $(16384)) + (r29_z % $(16384))), dtype=tl.float32) + tl.load($(vmul_11_ptr) + ((((r29_z / $(67108864)) % $(2)) * $(67108864)) + (((r29_z / $(16384)) % $(4096)) * $(16384)) + (r29_z % $(16384))), dtype=tl.float32))
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(rows)])
    tl.store($(vadd_4_ptr) + r29_z, r29_value)
  }

theorem widthOriginal29_exact : widthOriginal29 134217728=original29 := rfl

def runOriginal29 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal29 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal29 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "vadd_3") (lower1 : 134217728≤b "vmul_11") (fit : rows≤134217728) (out : rows≤b "vadd_4") :
    Safety.traceSafeList (model rest) b (widthOriginal29 rows).surfaceBody s := by
  simp [widthOriginal29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal29 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_4" ∨ rows ≤ i) :
    (runOriginal29 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal29]
  exact DenseRoundtrip.dense_frame rows "vadd_4" _ _ r i outside

#axiomsClean safeOriginal29
#axiomsClean frameOriginal29

def widthCandidate29 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  let candidate_vmul_11_ptr : RegionName := "candidate_vmul_11"
  let candidate_vadd_4_ptr : RegionName := "candidate_vadd_4"
  triton {
    r29_z = tl.arange($(rows))
    r29_value = (tl.load($(candidate_vadd_3_ptr) + ((((r29_z / $(67108864)) % $(2)) * $(67108864)) + (((r29_z / $(16384)) % $(4096)) * $(16384)) + (r29_z % $(16384))), dtype=tl.float32) + tl.load($(candidate_vmul_11_ptr) + ((((r29_z / $(67108864)) % $(2)) * $(67108864)) + (((r29_z / $(16384)) % $(4096)) * $(16384)) + (r29_z % $(16384))), dtype=tl.float32))
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(rows)])
    tl.store($(candidate_vadd_4_ptr) + r29_z, r29_value)
  }

theorem widthCandidate29_exact : widthCandidate29 134217728=candidate29 := rfl

def runCandidate29 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate29 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate29 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "candidate_vadd_3") (lower1 : 134217728≤b "candidate_vmul_11") (fit : rows≤134217728) (out : rows≤b "candidate_vadd_4") :
    Safety.traceSafeList (model rest) b (widthCandidate29 rows).surfaceBody s := by
  simp [widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate29 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_4" ∨ rows ≤ i) :
    (runCandidate29 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate29]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_4" _ _ r i outside

#axiomsClean safeCandidate29
#axiomsClean frameCandidate29

theorem values29 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤134217728)
    (same0 : ∀ off, off<134217728 → s.mem "vadd_3" off=t.mem "candidate_vadd_3" off) (same1 : ∀ off, off<134217728 → s.mem "vmul_11" off=t.mem "candidate_vmul_11" off)
    (j : Fin rows) :
    (runOriginal29 rest rows s).val.mem "vadd_4" j.val =
      (runCandidate29 rest rows t).val.mem "candidate_vadd_4" j.val := by
  have inside := j.isLt
  simp only [runOriginal29,runCandidate29]
  rw [PointwiseScratch.dense_at rows "vadd_4" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_4" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values29

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written29 : RegionPair := ⟨"vadd_4","candidate_vadd_4",134217728⟩

attribute [local irreducible] runOriginal29 runCandidate29 in
theorem pairedAt29 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_vadd_3 : 134217728 ≤ limits "vadd_3") (cap_vmul_11 : 134217728 ≤ limits "vmul_11") (cap_candidate_vadd_3 : 134217728 ≤ limits "candidate_vadd_3") (cap_candidate_vmul_11 : 134217728 ≤ limits "candidate_vmul_11") (cap_vadd_4 : 134217728 ≤ limits "vadd_4") (cap_candidate_vadd_4 : 134217728 ≤ limits "candidate_vadd_4") (same0 : ∀ off, off < 134217728 → s.mem "vadd_3" off = t.mem "candidate_vadd_3" off) (same1 : ∀ off, off < 134217728 → s.mem "vmul_11" off = t.mem "candidate_vmul_11" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal29 rows).surfaceBody (widthCandidate29 rows).surfaceBody
      ⟨"vadd_4","candidate_vadd_4",rows⟩ s t a b := by
  have leftSafe := safeOriginal29 rest rows s limits cap_vadd_3 cap_vmul_11 fit (fit.trans cap_vadd_4)
  have rightSafe := safeCandidate29 rest rows t limits cap_candidate_vadd_3 cap_candidate_vmul_11 fit (fit.trans cap_candidate_vadd_4)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal29 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate29 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_4" i=b.mem "candidate_vadd_4" i
    rw [ha,hb]
    exact values29 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal29 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate29 rest rows t r i outside

theorem pairedStage29 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_3 : 134217728 ≤ limits "vadd_3") (cap_vmul_11 : 134217728 ≤ limits "vmul_11") (cap_candidate_vadd_3 : 134217728 ≤ limits "candidate_vadd_3") (cap_candidate_vmul_11 : 134217728 ≤ limits "candidate_vmul_11") (cap_vadd_4 : 134217728 ≤ limits "vadd_4") (cap_candidate_vadd_4 : 134217728 ≤ limits "candidate_vadd_4") (same0 : ∀ off, off < 134217728 → s.mem "vadd_3" off = t.mem "candidate_vadd_3" off) (same1 : ∀ off, off < 134217728 → s.mem "vmul_11" off = t.mem "candidate_vmul_11" off) :
    ∃ a b, StageResult (model rest) limits original29.surfaceBody candidate29.surfaceBody written29 s t a b := by
  simpa only [widthOriginal29_exact,widthCandidate29_exact,written29] using
    pairedAt29 rest limits s t 134217728 (Nat.le_refl _) cap_vadd_3 cap_vmul_11 cap_candidate_vadd_3 cap_candidate_vmul_11 cap_vadd_4 cap_candidate_vadd_4 same0 same1

#axiomsClean pairedAt29

#axiomsClean pairedStage29
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
