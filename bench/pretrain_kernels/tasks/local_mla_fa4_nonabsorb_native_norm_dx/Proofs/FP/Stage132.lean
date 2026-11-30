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

def widthOriginal132 (rows : Nat) : ComputeKernel :=
  let vrsqrt_1_ptr : RegionName := "vrsqrt_1"
  let vmul_31_ptr : RegionName := "vmul_31"
  let vmul_33_ptr : RegionName := "vmul_33"
  triton {
    r132_z = tl.arange($(rows))
    r132_value = (tl.load($(vmul_31_ptr) + ((((r132_z / $(32768)) % $(2)) * $(32768)) + (((r132_z / $(256)) % $(128)) * $(256)) + (r132_z % $(256))), dtype=tl.float32) * tl.load($(vrsqrt_1_ptr) + ((((r132_z / $(32768)) % $(2)) * $(128)) + ((r132_z / $(256)) % $(128))), dtype=tl.float32))
    r132_value = r132_value.to(tl.float32)
    r132_value = tl.broadcast_to(r132_value, [$(rows)])
    tl.store($(vmul_33_ptr) + r132_z, r132_value)
  }

theorem widthOriginal132_exact : widthOriginal132 65536=original132 := rfl

def runOriginal132 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal132 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal132,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal132 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_31") (lower1 : 256≤b "vrsqrt_1") (fit : rows≤65536) (out : rows≤b "vmul_33") :
    Safety.traceSafeList (model rest) b (widthOriginal132 rows).surfaceBody s := by
  simp [widthOriginal132,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal132 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_33" ∨ rows ≤ i) :
    (runOriginal132 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal132]
  exact DenseRoundtrip.dense_frame rows "vmul_33" _ _ r i outside

#axiomsClean safeOriginal132
#axiomsClean frameOriginal132

def widthCandidate132 (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_1_ptr : RegionName := "candidate_vrsqrt_1"
  let candidate_vmul_31_ptr : RegionName := "candidate_vmul_31"
  let candidate_vmul_33_ptr : RegionName := "candidate_vmul_33"
  triton {
    r132_z = tl.arange($(rows))
    r132_value = (tl.load($(candidate_vmul_31_ptr) + ((((r132_z / $(32768)) % $(2)) * $(32768)) + (((r132_z / $(256)) % $(128)) * $(256)) + (r132_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vrsqrt_1_ptr) + ((((r132_z / $(32768)) % $(2)) * $(128)) + ((r132_z / $(256)) % $(128))), dtype=tl.float32))
    r132_value = r132_value.to(tl.float32)
    r132_value = tl.broadcast_to(r132_value, [$(rows)])
    tl.store($(candidate_vmul_33_ptr) + r132_z, r132_value)
  }

theorem widthCandidate132_exact : widthCandidate132 65536=candidate132 := rfl

def runCandidate132 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate132 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate132,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate132 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_31") (lower1 : 256≤b "candidate_vrsqrt_1") (fit : rows≤65536) (out : rows≤b "candidate_vmul_33") :
    Safety.traceSafeList (model rest) b (widthCandidate132 rows).surfaceBody s := by
  simp [widthCandidate132,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate132 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_33" ∨ rows ≤ i) :
    (runCandidate132 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate132]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_33" _ _ r i outside

#axiomsClean safeCandidate132
#axiomsClean frameCandidate132

theorem values132 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_31" off=t.mem "candidate_vmul_31" off) (same1 : ∀ off, off<256 → s.mem "vrsqrt_1" off=t.mem "candidate_vrsqrt_1" off)
    (j : Fin rows) :
    (runOriginal132 rest rows s).val.mem "vmul_33" j.val =
      (runCandidate132 rest rows t).val.mem "candidate_vmul_33" j.val := by
  have inside := j.isLt
  simp only [runOriginal132,runCandidate132]
  rw [PointwiseScratch.dense_at rows "vmul_33" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_33" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values132

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written132 : RegionPair := ⟨"vmul_33","candidate_vmul_33",65536⟩

attribute [local irreducible] runOriginal132 runCandidate132 in
theorem pairedAt132 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_31 : 65536 ≤ limits "vmul_31") (cap_vrsqrt_1 : 256 ≤ limits "vrsqrt_1") (cap_candidate_vmul_31 : 65536 ≤ limits "candidate_vmul_31") (cap_candidate_vrsqrt_1 : 256 ≤ limits "candidate_vrsqrt_1") (cap_vmul_33 : 65536 ≤ limits "vmul_33") (cap_candidate_vmul_33 : 65536 ≤ limits "candidate_vmul_33") (same0 : ∀ off, off < 65536 → s.mem "vmul_31" off = t.mem "candidate_vmul_31" off) (same1 : ∀ off, off < 256 → s.mem "vrsqrt_1" off = t.mem "candidate_vrsqrt_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal132 rows).surfaceBody (widthCandidate132 rows).surfaceBody
      ⟨"vmul_33","candidate_vmul_33",rows⟩ s t a b := by
  have leftSafe := safeOriginal132 rest rows s limits cap_vmul_31 cap_vrsqrt_1 fit (fit.trans cap_vmul_33)
  have rightSafe := safeCandidate132 rest rows t limits cap_candidate_vmul_31 cap_candidate_vrsqrt_1 fit (fit.trans cap_candidate_vmul_33)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal132 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate132 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_33" i=b.mem "candidate_vmul_33" i
    rw [ha,hb]
    exact values132 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal132 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate132 rest rows t r i outside

theorem pairedStage132 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_31 : 65536 ≤ limits "vmul_31") (cap_vrsqrt_1 : 256 ≤ limits "vrsqrt_1") (cap_candidate_vmul_31 : 65536 ≤ limits "candidate_vmul_31") (cap_candidate_vrsqrt_1 : 256 ≤ limits "candidate_vrsqrt_1") (cap_vmul_33 : 65536 ≤ limits "vmul_33") (cap_candidate_vmul_33 : 65536 ≤ limits "candidate_vmul_33") (same0 : ∀ off, off < 65536 → s.mem "vmul_31" off = t.mem "candidate_vmul_31" off) (same1 : ∀ off, off < 256 → s.mem "vrsqrt_1" off = t.mem "candidate_vrsqrt_1" off) :
    ∃ a b, StageResult (model rest) limits original132.surfaceBody candidate132.surfaceBody written132 s t a b := by
  simpa only [widthOriginal132_exact,widthCandidate132_exact,written132] using
    pairedAt132 rest limits s t 65536 (Nat.le_refl _) cap_vmul_31 cap_vrsqrt_1 cap_candidate_vmul_31 cap_candidate_vrsqrt_1 cap_vmul_33 cap_candidate_vmul_33 same0 same1

#axiomsClean pairedAt132

#axiomsClean pairedStage132
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
