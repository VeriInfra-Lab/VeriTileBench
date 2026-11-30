import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal44 (rows : Nat) : ComputeKernel :=
  let vmul_15_ptr : RegionName := "vmul_15"
  let vmul_16_ptr : RegionName := "vmul_16"
  let vsub_1_ptr : RegionName := "vsub_1"
  triton {
    r44_z = tl.arange($(rows))
    r44_value = (tl.load($(vmul_15_ptr) + ((((r44_z / $(4096)) % $(2)) * $(4096)) + (((r44_z / $(32)) % $(128)) * $(32)) + (r44_z % $(32))), dtype=tl.bfloat16) - tl.load($(vmul_16_ptr) + ((((r44_z / $(4096)) % $(2)) * $(4096)) + (((r44_z / $(32)) % $(128)) * $(32)) + (r44_z % $(32))), dtype=tl.bfloat16))
    r44_value = r44_value.to(tl.bfloat16)
    r44_value = tl.broadcast_to(r44_value, [$(rows)])
    tl.store($(vsub_1_ptr) + r44_z, r44_value)
  }

theorem widthOriginal44_exact : widthOriginal44 8192=original44 := rfl

def runOriginal44 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal44 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal44,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal44 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vmul_15") (lower1 : 8192≤b "vmul_16") (fit : rows≤8192) (out : rows≤b "vsub_1") :
    Safety.traceSafeList (model rest) b (widthOriginal44 rows).surfaceBody s := by
  simp [widthOriginal44,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal44 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsub_1" ∨ rows ≤ i) :
    (runOriginal44 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal44]
  exact DenseRoundtrip.dense_frame rows "vsub_1" _ _ r i outside

#axiomsClean safeOriginal44
#axiomsClean frameOriginal44

def widthCandidate44 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_15_ptr : RegionName := "candidate_vmul_15"
  let candidate_vmul_16_ptr : RegionName := "candidate_vmul_16"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  triton {
    r44_z = tl.arange($(rows))
    r44_value = (tl.load($(candidate_vmul_15_ptr) + ((((r44_z / $(4096)) % $(2)) * $(4096)) + (((r44_z / $(32)) % $(128)) * $(32)) + (r44_z % $(32))), dtype=tl.bfloat16) - tl.load($(candidate_vmul_16_ptr) + ((((r44_z / $(4096)) % $(2)) * $(4096)) + (((r44_z / $(32)) % $(128)) * $(32)) + (r44_z % $(32))), dtype=tl.bfloat16))
    r44_value = r44_value.to(tl.bfloat16)
    r44_value = tl.broadcast_to(r44_value, [$(rows)])
    tl.store($(candidate_vsub_1_ptr) + r44_z, r44_value)
  }

theorem widthCandidate44_exact : widthCandidate44 8192=candidate44 := rfl

def runCandidate44 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate44 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate44,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate44 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vmul_15") (lower1 : 8192≤b "candidate_vmul_16") (fit : rows≤8192) (out : rows≤b "candidate_vsub_1") :
    Safety.traceSafeList (model rest) b (widthCandidate44 rows).surfaceBody s := by
  simp [widthCandidate44,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate44 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsub_1" ∨ rows ≤ i) :
    (runCandidate44 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate44]
  exact DenseRoundtrip.dense_frame rows "candidate_vsub_1" _ _ r i outside

#axiomsClean safeCandidate44
#axiomsClean frameCandidate44

theorem values44 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<8192 → s.mem "vmul_15" off=t.mem "candidate_vmul_15" off) (same1 : ∀ off, off<8192 → s.mem "vmul_16" off=t.mem "candidate_vmul_16" off)
    (j : Fin rows) :
    (runOriginal44 rest rows s).val.mem "vsub_1" j.val =
      (runCandidate44 rest rows t).val.mem "candidate_vsub_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal44,runCandidate44]
  rw [PointwiseScratch.dense_at rows "vsub_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsub_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values44

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written44 : RegionPair := ⟨"vsub_1","candidate_vsub_1",8192⟩

attribute [local irreducible] runOriginal44 runCandidate44 in
theorem pairedAt44 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vmul_15 : 8192 ≤ limits "vmul_15") (cap_vmul_16 : 8192 ≤ limits "vmul_16") (cap_candidate_vmul_15 : 8192 ≤ limits "candidate_vmul_15") (cap_candidate_vmul_16 : 8192 ≤ limits "candidate_vmul_16") (cap_vsub_1 : 8192 ≤ limits "vsub_1") (cap_candidate_vsub_1 : 8192 ≤ limits "candidate_vsub_1") (same0 : ∀ off, off < 8192 → s.mem "vmul_15" off = t.mem "candidate_vmul_15" off) (same1 : ∀ off, off < 8192 → s.mem "vmul_16" off = t.mem "candidate_vmul_16" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal44 rows).surfaceBody (widthCandidate44 rows).surfaceBody
      ⟨"vsub_1","candidate_vsub_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal44 rest rows s limits cap_vmul_15 cap_vmul_16 fit (fit.trans cap_vsub_1)
  have rightSafe := safeCandidate44 rest rows t limits cap_candidate_vmul_15 cap_candidate_vmul_16 fit (fit.trans cap_candidate_vsub_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal44 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate44 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsub_1" i=b.mem "candidate_vsub_1" i
    rw [ha,hb]
    exact values44 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal44 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate44 rest rows t r i outside

theorem pairedStage44 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_15 : 8192 ≤ limits "vmul_15") (cap_vmul_16 : 8192 ≤ limits "vmul_16") (cap_candidate_vmul_15 : 8192 ≤ limits "candidate_vmul_15") (cap_candidate_vmul_16 : 8192 ≤ limits "candidate_vmul_16") (cap_vsub_1 : 8192 ≤ limits "vsub_1") (cap_candidate_vsub_1 : 8192 ≤ limits "candidate_vsub_1") (same0 : ∀ off, off < 8192 → s.mem "vmul_15" off = t.mem "candidate_vmul_15" off) (same1 : ∀ off, off < 8192 → s.mem "vmul_16" off = t.mem "candidate_vmul_16" off) :
    ∃ a b, StageResult (model rest) limits original44.surfaceBody candidate44.surfaceBody written44 s t a b := by
  simpa only [widthOriginal44_exact,widthCandidate44_exact,written44] using
    pairedAt44 rest limits s t 8192 (Nat.le_refl _) cap_vmul_15 cap_vmul_16 cap_candidate_vmul_15 cap_candidate_vmul_16 cap_vsub_1 cap_candidate_vsub_1 same0 same1

#axiomsClean pairedAt44

#axiomsClean pairedStage44
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
