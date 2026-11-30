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

def widthOriginal158 (rows : Nat) : ComputeKernel :=
  let vmul_40_ptr : RegionName := "vmul_40"
  let vmul_44_ptr : RegionName := "vmul_44"
  let vadd_19_ptr : RegionName := "vadd_19"
  triton {
    r158_z = tl.arange($(rows))
    r158_value = (tl.load($(vmul_40_ptr) + ((((r158_z / $(32768)) % $(2)) * $(32768)) + (((r158_z / $(256)) % $(128)) * $(256)) + (r158_z % $(256))), dtype=tl.float32) + tl.load($(vmul_44_ptr) + ((((r158_z / $(32768)) % $(2)) * $(32768)) + (((r158_z / $(256)) % $(128)) * $(256)) + (r158_z % $(256))), dtype=tl.float32))
    r158_value = r158_value.to(tl.float32)
    r158_value = tl.broadcast_to(r158_value, [$(rows)])
    tl.store($(vadd_19_ptr) + r158_z, r158_value)
  }

theorem widthOriginal158_exact : widthOriginal158 65536=original158 := rfl

def runOriginal158 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal158 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal158,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal158 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_40") (lower1 : 65536≤b "vmul_44") (fit : rows≤65536) (out : rows≤b "vadd_19") :
    Safety.traceSafeList (model rest) b (widthOriginal158 rows).surfaceBody s := by
  simp [widthOriginal158,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal158 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_19" ∨ rows ≤ i) :
    (runOriginal158 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal158]
  exact DenseRoundtrip.dense_frame rows "vadd_19" _ _ r i outside

#axiomsClean safeOriginal158
#axiomsClean frameOriginal158

def widthCandidate158 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_40_ptr : RegionName := "candidate_vmul_40"
  let candidate_vmul_44_ptr : RegionName := "candidate_vmul_44"
  let candidate_vadd_19_ptr : RegionName := "candidate_vadd_19"
  triton {
    r158_z = tl.arange($(rows))
    r158_value = (tl.load($(candidate_vmul_40_ptr) + ((((r158_z / $(32768)) % $(2)) * $(32768)) + (((r158_z / $(256)) % $(128)) * $(256)) + (r158_z % $(256))), dtype=tl.float32) + tl.load($(candidate_vmul_44_ptr) + ((((r158_z / $(32768)) % $(2)) * $(32768)) + (((r158_z / $(256)) % $(128)) * $(256)) + (r158_z % $(256))), dtype=tl.float32))
    r158_value = r158_value.to(tl.float32)
    r158_value = tl.broadcast_to(r158_value, [$(rows)])
    tl.store($(candidate_vadd_19_ptr) + r158_z, r158_value)
  }

theorem widthCandidate158_exact : widthCandidate158 65536=candidate158 := rfl

def runCandidate158 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate158 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate158,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate158 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_40") (lower1 : 65536≤b "candidate_vmul_44") (fit : rows≤65536) (out : rows≤b "candidate_vadd_19") :
    Safety.traceSafeList (model rest) b (widthCandidate158 rows).surfaceBody s := by
  simp [widthCandidate158,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate158 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_19" ∨ rows ≤ i) :
    (runCandidate158 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate158]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_19" _ _ r i outside

#axiomsClean safeCandidate158
#axiomsClean frameCandidate158

theorem values158 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_40" off=t.mem "candidate_vmul_40" off) (same1 : ∀ off, off<65536 → s.mem "vmul_44" off=t.mem "candidate_vmul_44" off)
    (j : Fin rows) :
    (runOriginal158 rest rows s).val.mem "vadd_19" j.val =
      (runCandidate158 rest rows t).val.mem "candidate_vadd_19" j.val := by
  have inside := j.isLt
  simp only [runOriginal158,runCandidate158]
  rw [PointwiseScratch.dense_at rows "vadd_19" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_19" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values158

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written158 : RegionPair := ⟨"vadd_19","candidate_vadd_19",65536⟩

attribute [local irreducible] runOriginal158 runCandidate158 in
theorem pairedAt158 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_40 : 65536 ≤ limits "vmul_40") (cap_vmul_44 : 65536 ≤ limits "vmul_44") (cap_candidate_vmul_40 : 65536 ≤ limits "candidate_vmul_40") (cap_candidate_vmul_44 : 65536 ≤ limits "candidate_vmul_44") (cap_vadd_19 : 65536 ≤ limits "vadd_19") (cap_candidate_vadd_19 : 65536 ≤ limits "candidate_vadd_19") (same0 : ∀ off, off < 65536 → s.mem "vmul_40" off = t.mem "candidate_vmul_40" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_44" off = t.mem "candidate_vmul_44" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal158 rows).surfaceBody (widthCandidate158 rows).surfaceBody
      ⟨"vadd_19","candidate_vadd_19",rows⟩ s t a b := by
  have leftSafe := safeOriginal158 rest rows s limits cap_vmul_40 cap_vmul_44 fit (fit.trans cap_vadd_19)
  have rightSafe := safeCandidate158 rest rows t limits cap_candidate_vmul_40 cap_candidate_vmul_44 fit (fit.trans cap_candidate_vadd_19)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal158 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate158 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_19" i=b.mem "candidate_vadd_19" i
    rw [ha,hb]
    exact values158 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal158 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate158 rest rows t r i outside

theorem pairedStage158 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_40 : 65536 ≤ limits "vmul_40") (cap_vmul_44 : 65536 ≤ limits "vmul_44") (cap_candidate_vmul_40 : 65536 ≤ limits "candidate_vmul_40") (cap_candidate_vmul_44 : 65536 ≤ limits "candidate_vmul_44") (cap_vadd_19 : 65536 ≤ limits "vadd_19") (cap_candidate_vadd_19 : 65536 ≤ limits "candidate_vadd_19") (same0 : ∀ off, off < 65536 → s.mem "vmul_40" off = t.mem "candidate_vmul_40" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_44" off = t.mem "candidate_vmul_44" off) :
    ∃ a b, StageResult (model rest) limits original158.surfaceBody candidate158.surfaceBody written158 s t a b := by
  simpa only [widthOriginal158_exact,widthCandidate158_exact,written158] using
    pairedAt158 rest limits s t 65536 (Nat.le_refl _) cap_vmul_40 cap_vmul_44 cap_candidate_vmul_40 cap_candidate_vmul_44 cap_vadd_19 cap_candidate_vadd_19 same0 same1

#axiomsClean pairedAt158

#axiomsClean pairedStage158
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
