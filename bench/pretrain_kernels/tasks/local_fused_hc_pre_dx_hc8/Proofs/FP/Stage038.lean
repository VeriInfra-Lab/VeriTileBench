import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal38 (rows : Nat) : ComputeKernel :=
  let vadd_6_ptr : RegionName := "vadd_6"
  let vmul_15_ptr : RegionName := "vmul_15"
  let vadd_7_ptr : RegionName := "vadd_7"
  triton {
    r38_z = tl.arange($(rows))
    r38_value = (tl.load($(vadd_6_ptr) + ((((r38_z / $(67108864)) % $(2)) * $(67108864)) + (((r38_z / $(16384)) % $(4096)) * $(16384)) + (r38_z % $(16384))), dtype=tl.float32) + tl.load($(vmul_15_ptr) + ((((r38_z / $(67108864)) % $(2)) * $(67108864)) + (((r38_z / $(16384)) % $(4096)) * $(16384)) + (r38_z % $(16384))), dtype=tl.float32))
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(rows)])
    tl.store($(vadd_7_ptr) + r38_z, r38_value)
  }

theorem widthOriginal38_exact : widthOriginal38 134217728=original38 := rfl

def runOriginal38 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal38 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal38 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "vadd_6") (lower1 : 134217728≤b "vmul_15") (fit : rows≤134217728) (out : rows≤b "vadd_7") :
    Safety.traceSafeList (model rest) b (widthOriginal38 rows).surfaceBody s := by
  simp [widthOriginal38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal38 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_7" ∨ rows ≤ i) :
    (runOriginal38 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal38]
  exact DenseRoundtrip.dense_frame rows "vadd_7" _ _ r i outside

#axiomsClean safeOriginal38
#axiomsClean frameOriginal38

def widthCandidate38 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  let candidate_vmul_15_ptr : RegionName := "candidate_vmul_15"
  let candidate_vadd_7_ptr : RegionName := "candidate_vadd_7"
  triton {
    r38_z = tl.arange($(rows))
    r38_value = (tl.load($(candidate_vadd_6_ptr) + ((((r38_z / $(67108864)) % $(2)) * $(67108864)) + (((r38_z / $(16384)) % $(4096)) * $(16384)) + (r38_z % $(16384))), dtype=tl.float32) + tl.load($(candidate_vmul_15_ptr) + ((((r38_z / $(67108864)) % $(2)) * $(67108864)) + (((r38_z / $(16384)) % $(4096)) * $(16384)) + (r38_z % $(16384))), dtype=tl.float32))
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(rows)])
    tl.store($(candidate_vadd_7_ptr) + r38_z, r38_value)
  }

theorem widthCandidate38_exact : widthCandidate38 134217728=candidate38 := rfl

def runCandidate38 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate38 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate38 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "candidate_vadd_6") (lower1 : 134217728≤b "candidate_vmul_15") (fit : rows≤134217728) (out : rows≤b "candidate_vadd_7") :
    Safety.traceSafeList (model rest) b (widthCandidate38 rows).surfaceBody s := by
  simp [widthCandidate38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate38 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_7" ∨ rows ≤ i) :
    (runCandidate38 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate38]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_7" _ _ r i outside

#axiomsClean safeCandidate38
#axiomsClean frameCandidate38

theorem values38 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤134217728)
    (same0 : ∀ off, off<134217728 → s.mem "vadd_6" off=t.mem "candidate_vadd_6" off) (same1 : ∀ off, off<134217728 → s.mem "vmul_15" off=t.mem "candidate_vmul_15" off)
    (j : Fin rows) :
    (runOriginal38 rest rows s).val.mem "vadd_7" j.val =
      (runCandidate38 rest rows t).val.mem "candidate_vadd_7" j.val := by
  have inside := j.isLt
  simp only [runOriginal38,runCandidate38]
  rw [PointwiseScratch.dense_at rows "vadd_7" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_7" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values38

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written38 : RegionPair := ⟨"vadd_7","candidate_vadd_7",134217728⟩

attribute [local irreducible] runOriginal38 runCandidate38 in
theorem pairedAt38 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_vadd_6 : 134217728 ≤ limits "vadd_6") (cap_vmul_15 : 134217728 ≤ limits "vmul_15") (cap_candidate_vadd_6 : 134217728 ≤ limits "candidate_vadd_6") (cap_candidate_vmul_15 : 134217728 ≤ limits "candidate_vmul_15") (cap_vadd_7 : 134217728 ≤ limits "vadd_7") (cap_candidate_vadd_7 : 134217728 ≤ limits "candidate_vadd_7") (same0 : ∀ off, off < 134217728 → s.mem "vadd_6" off = t.mem "candidate_vadd_6" off) (same1 : ∀ off, off < 134217728 → s.mem "vmul_15" off = t.mem "candidate_vmul_15" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal38 rows).surfaceBody (widthCandidate38 rows).surfaceBody
      ⟨"vadd_7","candidate_vadd_7",rows⟩ s t a b := by
  have leftSafe := safeOriginal38 rest rows s limits cap_vadd_6 cap_vmul_15 fit (fit.trans cap_vadd_7)
  have rightSafe := safeCandidate38 rest rows t limits cap_candidate_vadd_6 cap_candidate_vmul_15 fit (fit.trans cap_candidate_vadd_7)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal38 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate38 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_7" i=b.mem "candidate_vadd_7" i
    rw [ha,hb]
    exact values38 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal38 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate38 rest rows t r i outside

theorem pairedStage38 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_6 : 134217728 ≤ limits "vadd_6") (cap_vmul_15 : 134217728 ≤ limits "vmul_15") (cap_candidate_vadd_6 : 134217728 ≤ limits "candidate_vadd_6") (cap_candidate_vmul_15 : 134217728 ≤ limits "candidate_vmul_15") (cap_vadd_7 : 134217728 ≤ limits "vadd_7") (cap_candidate_vadd_7 : 134217728 ≤ limits "candidate_vadd_7") (same0 : ∀ off, off < 134217728 → s.mem "vadd_6" off = t.mem "candidate_vadd_6" off) (same1 : ∀ off, off < 134217728 → s.mem "vmul_15" off = t.mem "candidate_vmul_15" off) :
    ∃ a b, StageResult (model rest) limits original38.surfaceBody candidate38.surfaceBody written38 s t a b := by
  simpa only [widthOriginal38_exact,widthCandidate38_exact,written38] using
    pairedAt38 rest limits s t 134217728 (Nat.le_refl _) cap_vadd_6 cap_vmul_15 cap_candidate_vadd_6 cap_candidate_vmul_15 cap_vadd_7 cap_candidate_vadd_7 same0 same1

#axiomsClean pairedAt38

#axiomsClean pairedStage38
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
