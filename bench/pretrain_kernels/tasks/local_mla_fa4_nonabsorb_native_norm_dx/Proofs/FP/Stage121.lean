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

def widthOriginal121 (rows : Nat) : ComputeKernel :=
  let vmul_27_ptr : RegionName := "vmul_27"
  let vmul_30_ptr : RegionName := "vmul_30"
  let vadd_15_ptr : RegionName := "vadd_15"
  triton {
    r121_z = tl.arange($(rows))
    r121_value = (tl.load($(vmul_27_ptr) + ((((r121_z / $(32768)) % $(2)) * $(32768)) + (((r121_z / $(4096)) % $(8)) * $(4096)) + (((r121_z / $(32)) % $(128)) * $(32)) + (r121_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_30_ptr) + ((((r121_z / $(32768)) % $(2)) * $(32768)) + (((r121_z / $(4096)) % $(8)) * $(4096)) + (((r121_z / $(32)) % $(128)) * $(32)) + (r121_z % $(32))), dtype=tl.bfloat16))
    r121_value = r121_value.to(tl.bfloat16)
    r121_value = tl.broadcast_to(r121_value, [$(rows)])
    tl.store($(vadd_15_ptr) + r121_z, r121_value)
  }

theorem widthOriginal121_exact : widthOriginal121 65536=original121 := rfl

def runOriginal121 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal121 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal121,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal121 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_27") (lower1 : 65536≤b "vmul_30") (fit : rows≤65536) (out : rows≤b "vadd_15") :
    Safety.traceSafeList (model rest) b (widthOriginal121 rows).surfaceBody s := by
  simp [widthOriginal121,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal121 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_15" ∨ rows ≤ i) :
    (runOriginal121 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal121]
  exact DenseRoundtrip.dense_frame rows "vadd_15" _ _ r i outside

#axiomsClean safeOriginal121
#axiomsClean frameOriginal121

def widthCandidate121 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_27_ptr : RegionName := "candidate_vmul_27"
  let candidate_vmul_30_ptr : RegionName := "candidate_vmul_30"
  let candidate_vadd_15_ptr : RegionName := "candidate_vadd_15"
  triton {
    r121_z = tl.arange($(rows))
    r121_value = (tl.load($(candidate_vmul_27_ptr) + ((((r121_z / $(32768)) % $(2)) * $(32768)) + (((r121_z / $(4096)) % $(8)) * $(4096)) + (((r121_z / $(32)) % $(128)) * $(32)) + (r121_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_30_ptr) + ((((r121_z / $(32768)) % $(2)) * $(32768)) + (((r121_z / $(4096)) % $(8)) * $(4096)) + (((r121_z / $(32)) % $(128)) * $(32)) + (r121_z % $(32))), dtype=tl.bfloat16))
    r121_value = r121_value.to(tl.bfloat16)
    r121_value = tl.broadcast_to(r121_value, [$(rows)])
    tl.store($(candidate_vadd_15_ptr) + r121_z, r121_value)
  }

theorem widthCandidate121_exact : widthCandidate121 65536=candidate121 := rfl

def runCandidate121 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate121 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate121,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate121 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_27") (lower1 : 65536≤b "candidate_vmul_30") (fit : rows≤65536) (out : rows≤b "candidate_vadd_15") :
    Safety.traceSafeList (model rest) b (widthCandidate121 rows).surfaceBody s := by
  simp [widthCandidate121,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate121 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_15" ∨ rows ≤ i) :
    (runCandidate121 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate121]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_15" _ _ r i outside

#axiomsClean safeCandidate121
#axiomsClean frameCandidate121

theorem values121 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_27" off=t.mem "candidate_vmul_27" off) (same1 : ∀ off, off<65536 → s.mem "vmul_30" off=t.mem "candidate_vmul_30" off)
    (j : Fin rows) :
    (runOriginal121 rest rows s).val.mem "vadd_15" j.val =
      (runCandidate121 rest rows t).val.mem "candidate_vadd_15" j.val := by
  have inside := j.isLt
  simp only [runOriginal121,runCandidate121]
  rw [PointwiseScratch.dense_at rows "vadd_15" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_15" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values121

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written121 : RegionPair := ⟨"vadd_15","candidate_vadd_15",65536⟩

attribute [local irreducible] runOriginal121 runCandidate121 in
theorem pairedAt121 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_27 : 65536 ≤ limits "vmul_27") (cap_vmul_30 : 65536 ≤ limits "vmul_30") (cap_candidate_vmul_27 : 65536 ≤ limits "candidate_vmul_27") (cap_candidate_vmul_30 : 65536 ≤ limits "candidate_vmul_30") (cap_vadd_15 : 65536 ≤ limits "vadd_15") (cap_candidate_vadd_15 : 65536 ≤ limits "candidate_vadd_15") (same0 : ∀ off, off < 65536 → s.mem "vmul_27" off = t.mem "candidate_vmul_27" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_30" off = t.mem "candidate_vmul_30" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal121 rows).surfaceBody (widthCandidate121 rows).surfaceBody
      ⟨"vadd_15","candidate_vadd_15",rows⟩ s t a b := by
  have leftSafe := safeOriginal121 rest rows s limits cap_vmul_27 cap_vmul_30 fit (fit.trans cap_vadd_15)
  have rightSafe := safeCandidate121 rest rows t limits cap_candidate_vmul_27 cap_candidate_vmul_30 fit (fit.trans cap_candidate_vadd_15)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal121 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate121 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_15" i=b.mem "candidate_vadd_15" i
    rw [ha,hb]
    exact values121 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal121 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate121 rest rows t r i outside

theorem pairedStage121 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_27 : 65536 ≤ limits "vmul_27") (cap_vmul_30 : 65536 ≤ limits "vmul_30") (cap_candidate_vmul_27 : 65536 ≤ limits "candidate_vmul_27") (cap_candidate_vmul_30 : 65536 ≤ limits "candidate_vmul_30") (cap_vadd_15 : 65536 ≤ limits "vadd_15") (cap_candidate_vadd_15 : 65536 ≤ limits "candidate_vadd_15") (same0 : ∀ off, off < 65536 → s.mem "vmul_27" off = t.mem "candidate_vmul_27" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_30" off = t.mem "candidate_vmul_30" off) :
    ∃ a b, StageResult (model rest) limits original121.surfaceBody candidate121.surfaceBody written121 s t a b := by
  simpa only [widthOriginal121_exact,widthCandidate121_exact,written121] using
    pairedAt121 rest limits s t 65536 (Nat.le_refl _) cap_vmul_27 cap_vmul_30 cap_candidate_vmul_27 cap_candidate_vmul_30 cap_vadd_15 cap_candidate_vadd_15 same0 same1

#axiomsClean pairedAt121

#axiomsClean pairedStage121
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
