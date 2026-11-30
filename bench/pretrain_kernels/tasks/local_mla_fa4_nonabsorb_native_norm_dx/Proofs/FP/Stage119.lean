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

def widthOriginal119 (rows : Nat) : ComputeKernel :=
  let vmul_28_ptr : RegionName := "vmul_28"
  let vmul_29_ptr : RegionName := "vmul_29"
  let vadd_14_ptr : RegionName := "vadd_14"
  triton {
    r119_z = tl.arange($(rows))
    r119_value = (tl.load($(vmul_28_ptr) + ((((r119_z / $(32768)) % $(2)) * $(32768)) + (((r119_z / $(4096)) % $(8)) * $(4096)) + (((r119_z / $(32)) % $(128)) * $(32)) + (r119_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_29_ptr) + ((((r119_z / $(32768)) % $(2)) * $(32768)) + (((r119_z / $(4096)) % $(8)) * $(4096)) + (((r119_z / $(32)) % $(128)) * $(32)) + (r119_z % $(32))), dtype=tl.bfloat16))
    r119_value = r119_value.to(tl.bfloat16)
    r119_value = tl.broadcast_to(r119_value, [$(rows)])
    tl.store($(vadd_14_ptr) + r119_z, r119_value)
  }

theorem widthOriginal119_exact : widthOriginal119 65536=original119 := rfl

def runOriginal119 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal119 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal119,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal119 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_28") (lower1 : 65536≤b "vmul_29") (fit : rows≤65536) (out : rows≤b "vadd_14") :
    Safety.traceSafeList (model rest) b (widthOriginal119 rows).surfaceBody s := by
  simp [widthOriginal119,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal119 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_14" ∨ rows ≤ i) :
    (runOriginal119 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal119]
  exact DenseRoundtrip.dense_frame rows "vadd_14" _ _ r i outside

#axiomsClean safeOriginal119
#axiomsClean frameOriginal119

def widthCandidate119 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_28_ptr : RegionName := "candidate_vmul_28"
  let candidate_vmul_29_ptr : RegionName := "candidate_vmul_29"
  let candidate_vadd_14_ptr : RegionName := "candidate_vadd_14"
  triton {
    r119_z = tl.arange($(rows))
    r119_value = (tl.load($(candidate_vmul_28_ptr) + ((((r119_z / $(32768)) % $(2)) * $(32768)) + (((r119_z / $(4096)) % $(8)) * $(4096)) + (((r119_z / $(32)) % $(128)) * $(32)) + (r119_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_29_ptr) + ((((r119_z / $(32768)) % $(2)) * $(32768)) + (((r119_z / $(4096)) % $(8)) * $(4096)) + (((r119_z / $(32)) % $(128)) * $(32)) + (r119_z % $(32))), dtype=tl.bfloat16))
    r119_value = r119_value.to(tl.bfloat16)
    r119_value = tl.broadcast_to(r119_value, [$(rows)])
    tl.store($(candidate_vadd_14_ptr) + r119_z, r119_value)
  }

theorem widthCandidate119_exact : widthCandidate119 65536=candidate119 := rfl

def runCandidate119 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate119 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate119,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate119 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_28") (lower1 : 65536≤b "candidate_vmul_29") (fit : rows≤65536) (out : rows≤b "candidate_vadd_14") :
    Safety.traceSafeList (model rest) b (widthCandidate119 rows).surfaceBody s := by
  simp [widthCandidate119,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate119 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_14" ∨ rows ≤ i) :
    (runCandidate119 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate119]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_14" _ _ r i outside

#axiomsClean safeCandidate119
#axiomsClean frameCandidate119

theorem values119 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_28" off=t.mem "candidate_vmul_28" off) (same1 : ∀ off, off<65536 → s.mem "vmul_29" off=t.mem "candidate_vmul_29" off)
    (j : Fin rows) :
    (runOriginal119 rest rows s).val.mem "vadd_14" j.val =
      (runCandidate119 rest rows t).val.mem "candidate_vadd_14" j.val := by
  have inside := j.isLt
  simp only [runOriginal119,runCandidate119]
  rw [PointwiseScratch.dense_at rows "vadd_14" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_14" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values119

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written119 : RegionPair := ⟨"vadd_14","candidate_vadd_14",65536⟩

attribute [local irreducible] runOriginal119 runCandidate119 in
theorem pairedAt119 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_28 : 65536 ≤ limits "vmul_28") (cap_vmul_29 : 65536 ≤ limits "vmul_29") (cap_candidate_vmul_28 : 65536 ≤ limits "candidate_vmul_28") (cap_candidate_vmul_29 : 65536 ≤ limits "candidate_vmul_29") (cap_vadd_14 : 65536 ≤ limits "vadd_14") (cap_candidate_vadd_14 : 65536 ≤ limits "candidate_vadd_14") (same0 : ∀ off, off < 65536 → s.mem "vmul_28" off = t.mem "candidate_vmul_28" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_29" off = t.mem "candidate_vmul_29" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal119 rows).surfaceBody (widthCandidate119 rows).surfaceBody
      ⟨"vadd_14","candidate_vadd_14",rows⟩ s t a b := by
  have leftSafe := safeOriginal119 rest rows s limits cap_vmul_28 cap_vmul_29 fit (fit.trans cap_vadd_14)
  have rightSafe := safeCandidate119 rest rows t limits cap_candidate_vmul_28 cap_candidate_vmul_29 fit (fit.trans cap_candidate_vadd_14)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal119 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate119 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_14" i=b.mem "candidate_vadd_14" i
    rw [ha,hb]
    exact values119 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal119 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate119 rest rows t r i outside

theorem pairedStage119 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_28 : 65536 ≤ limits "vmul_28") (cap_vmul_29 : 65536 ≤ limits "vmul_29") (cap_candidate_vmul_28 : 65536 ≤ limits "candidate_vmul_28") (cap_candidate_vmul_29 : 65536 ≤ limits "candidate_vmul_29") (cap_vadd_14 : 65536 ≤ limits "vadd_14") (cap_candidate_vadd_14 : 65536 ≤ limits "candidate_vadd_14") (same0 : ∀ off, off < 65536 → s.mem "vmul_28" off = t.mem "candidate_vmul_28" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_29" off = t.mem "candidate_vmul_29" off) :
    ∃ a b, StageResult (model rest) limits original119.surfaceBody candidate119.surfaceBody written119 s t a b := by
  simpa only [widthOriginal119_exact,widthCandidate119_exact,written119] using
    pairedAt119 rest limits s t 65536 (Nat.le_refl _) cap_vmul_28 cap_vmul_29 cap_candidate_vmul_28 cap_candidate_vmul_29 cap_vadd_14 cap_candidate_vadd_14 same0 same1

#axiomsClean pairedAt119

#axiomsClean pairedStage119
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
