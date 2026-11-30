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

def widthOriginal112 (rows : Nat) : ComputeKernel :=
  let vmul_24_ptr : RegionName := "vmul_24"
  let vmul_25_ptr : RegionName := "vmul_25"
  let vadd_12_ptr : RegionName := "vadd_12"
  triton {
    r112_z = tl.arange($(rows))
    r112_value = (tl.load($(vmul_24_ptr) + ((((r112_z / $(4096)) % $(2)) * $(4096)) + (((r112_z / $(32)) % $(128)) * $(32)) + (r112_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_25_ptr) + ((((r112_z / $(4096)) % $(2)) * $(4096)) + (((r112_z / $(32)) % $(128)) * $(32)) + (r112_z % $(32))), dtype=tl.bfloat16))
    r112_value = r112_value.to(tl.bfloat16)
    r112_value = tl.broadcast_to(r112_value, [$(rows)])
    tl.store($(vadd_12_ptr) + r112_z, r112_value)
  }

theorem widthOriginal112_exact : widthOriginal112 8192=original112 := rfl

def runOriginal112 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal112 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal112,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal112 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vmul_24") (lower1 : 8192≤b "vmul_25") (fit : rows≤8192) (out : rows≤b "vadd_12") :
    Safety.traceSafeList (model rest) b (widthOriginal112 rows).surfaceBody s := by
  simp [widthOriginal112,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal112 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_12" ∨ rows ≤ i) :
    (runOriginal112 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal112]
  exact DenseRoundtrip.dense_frame rows "vadd_12" _ _ r i outside

#axiomsClean safeOriginal112
#axiomsClean frameOriginal112

def widthCandidate112 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_24_ptr : RegionName := "candidate_vmul_24"
  let candidate_vmul_25_ptr : RegionName := "candidate_vmul_25"
  let candidate_vadd_12_ptr : RegionName := "candidate_vadd_12"
  triton {
    r112_z = tl.arange($(rows))
    r112_value = (tl.load($(candidate_vmul_24_ptr) + ((((r112_z / $(4096)) % $(2)) * $(4096)) + (((r112_z / $(32)) % $(128)) * $(32)) + (r112_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_25_ptr) + ((((r112_z / $(4096)) % $(2)) * $(4096)) + (((r112_z / $(32)) % $(128)) * $(32)) + (r112_z % $(32))), dtype=tl.bfloat16))
    r112_value = r112_value.to(tl.bfloat16)
    r112_value = tl.broadcast_to(r112_value, [$(rows)])
    tl.store($(candidate_vadd_12_ptr) + r112_z, r112_value)
  }

theorem widthCandidate112_exact : widthCandidate112 8192=candidate112 := rfl

def runCandidate112 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate112 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate112,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate112 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vmul_24") (lower1 : 8192≤b "candidate_vmul_25") (fit : rows≤8192) (out : rows≤b "candidate_vadd_12") :
    Safety.traceSafeList (model rest) b (widthCandidate112 rows).surfaceBody s := by
  simp [widthCandidate112,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate112 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_12" ∨ rows ≤ i) :
    (runCandidate112 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate112]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_12" _ _ r i outside

#axiomsClean safeCandidate112
#axiomsClean frameCandidate112

theorem values112 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<8192 → s.mem "vmul_24" off=t.mem "candidate_vmul_24" off) (same1 : ∀ off, off<8192 → s.mem "vmul_25" off=t.mem "candidate_vmul_25" off)
    (j : Fin rows) :
    (runOriginal112 rest rows s).val.mem "vadd_12" j.val =
      (runCandidate112 rest rows t).val.mem "candidate_vadd_12" j.val := by
  have inside := j.isLt
  simp only [runOriginal112,runCandidate112]
  rw [PointwiseScratch.dense_at rows "vadd_12" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_12" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values112

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written112 : RegionPair := ⟨"vadd_12","candidate_vadd_12",8192⟩

attribute [local irreducible] runOriginal112 runCandidate112 in
theorem pairedAt112 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vmul_24 : 8192 ≤ limits "vmul_24") (cap_vmul_25 : 8192 ≤ limits "vmul_25") (cap_candidate_vmul_24 : 8192 ≤ limits "candidate_vmul_24") (cap_candidate_vmul_25 : 8192 ≤ limits "candidate_vmul_25") (cap_vadd_12 : 8192 ≤ limits "vadd_12") (cap_candidate_vadd_12 : 8192 ≤ limits "candidate_vadd_12") (same0 : ∀ off, off < 8192 → s.mem "vmul_24" off = t.mem "candidate_vmul_24" off) (same1 : ∀ off, off < 8192 → s.mem "vmul_25" off = t.mem "candidate_vmul_25" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal112 rows).surfaceBody (widthCandidate112 rows).surfaceBody
      ⟨"vadd_12","candidate_vadd_12",rows⟩ s t a b := by
  have leftSafe := safeOriginal112 rest rows s limits cap_vmul_24 cap_vmul_25 fit (fit.trans cap_vadd_12)
  have rightSafe := safeCandidate112 rest rows t limits cap_candidate_vmul_24 cap_candidate_vmul_25 fit (fit.trans cap_candidate_vadd_12)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal112 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate112 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_12" i=b.mem "candidate_vadd_12" i
    rw [ha,hb]
    exact values112 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal112 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate112 rest rows t r i outside

theorem pairedStage112 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_24 : 8192 ≤ limits "vmul_24") (cap_vmul_25 : 8192 ≤ limits "vmul_25") (cap_candidate_vmul_24 : 8192 ≤ limits "candidate_vmul_24") (cap_candidate_vmul_25 : 8192 ≤ limits "candidate_vmul_25") (cap_vadd_12 : 8192 ≤ limits "vadd_12") (cap_candidate_vadd_12 : 8192 ≤ limits "candidate_vadd_12") (same0 : ∀ off, off < 8192 → s.mem "vmul_24" off = t.mem "candidate_vmul_24" off) (same1 : ∀ off, off < 8192 → s.mem "vmul_25" off = t.mem "candidate_vmul_25" off) :
    ∃ a b, StageResult (model rest) limits original112.surfaceBody candidate112.surfaceBody written112 s t a b := by
  simpa only [widthOriginal112_exact,widthCandidate112_exact,written112] using
    pairedAt112 rest limits s t 8192 (Nat.le_refl _) cap_vmul_24 cap_vmul_25 cap_candidate_vmul_24 cap_candidate_vmul_25 cap_vadd_12 cap_candidate_vadd_12 same0 same1

#axiomsClean pairedAt112

#axiomsClean pairedStage112
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
