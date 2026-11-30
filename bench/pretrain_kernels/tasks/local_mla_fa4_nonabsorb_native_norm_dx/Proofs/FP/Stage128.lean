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

def widthOriginal128 (rows : Nat) : ComputeKernel :=
  let vadd_10_ptr : RegionName := "vadd_10"
  let vadd_17_ptr : RegionName := "vadd_17"
  let vcat_5_ptr : RegionName := "vcat_5"
  triton {
    r128_z = tl.arange($(rows))
    r128_value = tl.where((r128_z % $(192)) < $(128), tl.load($(vadd_10_ptr) + ((((((((r128_z / $(196608)) % $(2)) * $(131072)) + (((r128_z / $(192)) % $(128)) * $(1024)) + (((r128_z / $(24576)) % $(8)) * $(128)) + ((r128_z % $(192)) - $(0))) / $(1024)) % $(256)) * $(1536)) + (((((((r128_z / $(196608)) % $(2)) * $(131072)) + (((r128_z / $(192)) % $(128)) * $(1024)) + (((r128_z / $(24576)) % $(8)) * $(128)) + ((r128_z % $(192)) - $(0))) / $(128)) % $(8)) * $(192)) + (((((r128_z / $(196608)) % $(2)) * $(131072)) + (((r128_z / $(192)) % $(128)) * $(1024)) + (((r128_z / $(24576)) % $(8)) * $(128)) + ((r128_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(vadd_17_ptr) + ((((r128_z / $(196608)) % $(2)) * $(65536)) + (((r128_z / $(24576)) % $(8)) * $(8192)) + (((r128_z / $(192)) % $(128)) * $(64)) + (((r128_z % $(192)) - $(128)) % $(64))), dtype=tl.bfloat16))
    r128_value = r128_value.to(tl.bfloat16)
    r128_value = tl.broadcast_to(r128_value, [$(rows)])
    tl.store($(vcat_5_ptr) + r128_z, r128_value)
  }

theorem widthOriginal128_exact : widthOriginal128 393216=original128 := rfl

def runOriginal128 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal128 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal128,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal128 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vadd_10") (lower1 : 131072≤b "vadd_17") (fit : rows≤393216) (out : rows≤b "vcat_5") :
    Safety.traceSafeList (model rest) b (widthOriginal128 rows).surfaceBody s := by
  simp [widthOriginal128,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal128 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_5" ∨ rows ≤ i) :
    (runOriginal128 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal128]
  exact DenseRoundtrip.dense_frame rows "vcat_5" _ _ r i outside

#axiomsClean safeOriginal128
#axiomsClean frameOriginal128

def widthCandidate128 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vadd_17_ptr : RegionName := "candidate_vadd_17"
  let candidate_vcat_5_ptr : RegionName := "candidate_vcat_5"
  triton {
    r128_z = tl.arange($(rows))
    r128_value = tl.where((r128_z % $(192)) < $(128), tl.load($(candidate_vadd_10_ptr) + ((((((((r128_z / $(196608)) % $(2)) * $(131072)) + (((r128_z / $(192)) % $(128)) * $(1024)) + (((r128_z / $(24576)) % $(8)) * $(128)) + ((r128_z % $(192)) - $(0))) / $(1024)) % $(256)) * $(1536)) + (((((((r128_z / $(196608)) % $(2)) * $(131072)) + (((r128_z / $(192)) % $(128)) * $(1024)) + (((r128_z / $(24576)) % $(8)) * $(128)) + ((r128_z % $(192)) - $(0))) / $(128)) % $(8)) * $(192)) + (((((r128_z / $(196608)) % $(2)) * $(131072)) + (((r128_z / $(192)) % $(128)) * $(1024)) + (((r128_z / $(24576)) % $(8)) * $(128)) + ((r128_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vadd_17_ptr) + ((((r128_z / $(196608)) % $(2)) * $(65536)) + (((r128_z / $(24576)) % $(8)) * $(8192)) + (((r128_z / $(192)) % $(128)) * $(64)) + (((r128_z % $(192)) - $(128)) % $(64))), dtype=tl.bfloat16))
    r128_value = r128_value.to(tl.bfloat16)
    r128_value = tl.broadcast_to(r128_value, [$(rows)])
    tl.store($(candidate_vcat_5_ptr) + r128_z, r128_value)
  }

theorem widthCandidate128_exact : widthCandidate128 393216=candidate128 := rfl

def runCandidate128 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate128 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate128,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate128 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vadd_10") (lower1 : 131072≤b "candidate_vadd_17") (fit : rows≤393216) (out : rows≤b "candidate_vcat_5") :
    Safety.traceSafeList (model rest) b (widthCandidate128 rows).surfaceBody s := by
  simp [widthCandidate128,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate128 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_5" ∨ rows ≤ i) :
    (runCandidate128 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate128]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_5" _ _ r i outside

#axiomsClean safeCandidate128
#axiomsClean frameCandidate128

theorem values128 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<393216 → s.mem "vadd_10" off=t.mem "candidate_vadd_10" off) (same1 : ∀ off, off<131072 → s.mem "vadd_17" off=t.mem "candidate_vadd_17" off)
    (j : Fin rows) :
    (runOriginal128 rest rows s).val.mem "vcat_5" j.val =
      (runCandidate128 rest rows t).val.mem "candidate_vcat_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal128,runCandidate128]
  rw [PointwiseScratch.dense_at rows "vcat_5" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vcat_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values128

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written128 : RegionPair := ⟨"vcat_5","candidate_vcat_5",393216⟩

attribute [local irreducible] runOriginal128 runCandidate128 in
theorem pairedAt128 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_vadd_17 : 131072 ≤ limits "vadd_17") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (cap_candidate_vadd_17 : 131072 ≤ limits "candidate_vadd_17") (cap_vcat_5 : 393216 ≤ limits "vcat_5") (cap_candidate_vcat_5 : 393216 ≤ limits "candidate_vcat_5") (same0 : ∀ off, off < 393216 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) (same1 : ∀ off, off < 131072 → s.mem "vadd_17" off = t.mem "candidate_vadd_17" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal128 rows).surfaceBody (widthCandidate128 rows).surfaceBody
      ⟨"vcat_5","candidate_vcat_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal128 rest rows s limits cap_vadd_10 cap_vadd_17 fit (fit.trans cap_vcat_5)
  have rightSafe := safeCandidate128 rest rows t limits cap_candidate_vadd_10 cap_candidate_vadd_17 fit (fit.trans cap_candidate_vcat_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal128 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate128 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vcat_5" i=b.mem "candidate_vcat_5" i
    rw [ha,hb]
    exact values128 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal128 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate128 rest rows t r i outside

theorem pairedStage128 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_vadd_17 : 131072 ≤ limits "vadd_17") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (cap_candidate_vadd_17 : 131072 ≤ limits "candidate_vadd_17") (cap_vcat_5 : 393216 ≤ limits "vcat_5") (cap_candidate_vcat_5 : 393216 ≤ limits "candidate_vcat_5") (same0 : ∀ off, off < 393216 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) (same1 : ∀ off, off < 131072 → s.mem "vadd_17" off = t.mem "candidate_vadd_17" off) :
    ∃ a b, StageResult (model rest) limits original128.surfaceBody candidate128.surfaceBody written128 s t a b := by
  simpa only [widthOriginal128_exact,widthCandidate128_exact,written128] using
    pairedAt128 rest limits s t 393216 (Nat.le_refl _) cap_vadd_10 cap_vadd_17 cap_candidate_vadd_10 cap_candidate_vadd_17 cap_vcat_5 cap_candidate_vcat_5 same0 same1

#axiomsClean pairedAt128

#axiomsClean pairedStage128
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
