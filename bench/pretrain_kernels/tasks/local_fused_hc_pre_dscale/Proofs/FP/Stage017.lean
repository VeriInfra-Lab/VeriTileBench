import bench.pretrain_kernels.tasks.local_fused_hc_pre_dscale.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal17 (rows : Nat) : ComputeKernel :=
  let vsigmoid_1_ptr : RegionName := "vsigmoid_1"
  let vmul_6_ptr : RegionName := "vmul_6"
  let vsigmoid_backward_ptr : RegionName := "vsigmoid_backward"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = (tl.load($(vmul_6_ptr) + ((((r17_z / $(16384)) % $(2)) * $(16384)) + (((r17_z / $(4)) % $(4096)) * $(4)) + (r17_z % $(4))), dtype=tl.float32) * tl.load($(vsigmoid_1_ptr) + ((((r17_z / $(16384)) % $(2)) * $(16384)) + (((r17_z / $(4)) % $(4096)) * $(4)) + (r17_z % $(4))), dtype=tl.float32) * ($(1) - tl.load($(vsigmoid_1_ptr) + ((((r17_z / $(16384)) % $(2)) * $(16384)) + (((r17_z / $(4)) % $(4096)) * $(4)) + (r17_z % $(4))), dtype=tl.float32)))
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(vsigmoid_backward_ptr) + r17_z, r17_value)
  }

theorem widthOriginal17_exact : widthOriginal17 32768=original17 := rfl

def runOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "vmul_6") (lower1 : 32768≤b "vsigmoid_1") (fit : rows≤32768) (out : rows≤b "vsigmoid_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal17 rows).surfaceBody s := by
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsigmoid_backward" ∨ rows ≤ i) :
    (runOriginal17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal17]
  exact DenseRoundtrip.dense_frame rows "vsigmoid_backward" _ _ r i outside

#axiomsClean safeOriginal17
#axiomsClean frameOriginal17

def widthCandidate17 (rows : Nat) : ComputeKernel :=
  let candidate_vsigmoid_1_ptr : RegionName := "candidate_vsigmoid_1"
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  let candidate_vsigmoid_backward_ptr : RegionName := "candidate_vsigmoid_backward"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = (tl.load($(candidate_vmul_6_ptr) + ((((r17_z / $(16384)) % $(2)) * $(16384)) + (((r17_z / $(4)) % $(4096)) * $(4)) + (r17_z % $(4))), dtype=tl.float32) * tl.load($(candidate_vsigmoid_1_ptr) + ((((r17_z / $(16384)) % $(2)) * $(16384)) + (((r17_z / $(4)) % $(4096)) * $(4)) + (r17_z % $(4))), dtype=tl.float32) * ($(1) - tl.load($(candidate_vsigmoid_1_ptr) + ((((r17_z / $(16384)) % $(2)) * $(16384)) + (((r17_z / $(4)) % $(4096)) * $(4)) + (r17_z % $(4))), dtype=tl.float32)))
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(candidate_vsigmoid_backward_ptr) + r17_z, r17_value)
  }

theorem widthCandidate17_exact : widthCandidate17 32768=candidate17 := rfl

def runCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "candidate_vmul_6") (lower1 : 32768≤b "candidate_vsigmoid_1") (fit : rows≤32768) (out : rows≤b "candidate_vsigmoid_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate17 rows).surfaceBody s := by
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsigmoid_backward" ∨ rows ≤ i) :
    (runCandidate17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate17]
  exact DenseRoundtrip.dense_frame rows "candidate_vsigmoid_backward" _ _ r i outside

#axiomsClean safeCandidate17
#axiomsClean frameCandidate17

theorem values17 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤32768)
    (same0 : ∀ off, off<32768 → s.mem "vmul_6" off=t.mem "candidate_vmul_6" off) (same1 : ∀ off, off<32768 → s.mem "vsigmoid_1" off=t.mem "candidate_vsigmoid_1" off)
    (j : Fin rows) :
    (runOriginal17 rest rows s).val.mem "vsigmoid_backward" j.val =
      (runCandidate17 rest rows t).val.mem "candidate_vsigmoid_backward" j.val := by
  have inside := j.isLt
  simp only [runOriginal17,runCandidate17]
  rw [PointwiseScratch.dense_at rows "vsigmoid_backward" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsigmoid_backward" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values17

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written17 : RegionPair := ⟨"vsigmoid_backward","candidate_vsigmoid_backward",32768⟩

attribute [local irreducible] runOriginal17 runCandidate17 in
theorem pairedAt17 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32768) (cap_vmul_6 : 32768 ≤ limits "vmul_6") (cap_vsigmoid_1 : 32768 ≤ limits "vsigmoid_1") (cap_candidate_vmul_6 : 32768 ≤ limits "candidate_vmul_6") (cap_candidate_vsigmoid_1 : 32768 ≤ limits "candidate_vsigmoid_1") (cap_vsigmoid_backward : 32768 ≤ limits "vsigmoid_backward") (cap_candidate_vsigmoid_backward : 32768 ≤ limits "candidate_vsigmoid_backward") (same0 : ∀ off, off < 32768 → s.mem "vmul_6" off = t.mem "candidate_vmul_6" off) (same1 : ∀ off, off < 32768 → s.mem "vsigmoid_1" off = t.mem "candidate_vsigmoid_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal17 rows).surfaceBody (widthCandidate17 rows).surfaceBody
      ⟨"vsigmoid_backward","candidate_vsigmoid_backward",rows⟩ s t a b := by
  have leftSafe := safeOriginal17 rest rows s limits cap_vmul_6 cap_vsigmoid_1 fit (fit.trans cap_vsigmoid_backward)
  have rightSafe := safeCandidate17 rest rows t limits cap_candidate_vmul_6 cap_candidate_vsigmoid_1 fit (fit.trans cap_candidate_vsigmoid_backward)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal17 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate17 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsigmoid_backward" i=b.mem "candidate_vsigmoid_backward" i
    rw [ha,hb]
    exact values17 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal17 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate17 rest rows t r i outside

theorem pairedStage17 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_6 : 32768 ≤ limits "vmul_6") (cap_vsigmoid_1 : 32768 ≤ limits "vsigmoid_1") (cap_candidate_vmul_6 : 32768 ≤ limits "candidate_vmul_6") (cap_candidate_vsigmoid_1 : 32768 ≤ limits "candidate_vsigmoid_1") (cap_vsigmoid_backward : 32768 ≤ limits "vsigmoid_backward") (cap_candidate_vsigmoid_backward : 32768 ≤ limits "candidate_vsigmoid_backward") (same0 : ∀ off, off < 32768 → s.mem "vmul_6" off = t.mem "candidate_vmul_6" off) (same1 : ∀ off, off < 32768 → s.mem "vsigmoid_1" off = t.mem "candidate_vsigmoid_1" off) :
    ∃ a b, StageResult (model rest) limits original17.surfaceBody candidate17.surfaceBody written17 s t a b := by
  simpa only [widthOriginal17_exact,widthCandidate17_exact,written17] using
    pairedAt17 rest limits s t 32768 (Nat.le_refl _) cap_vmul_6 cap_vsigmoid_1 cap_candidate_vmul_6 cap_candidate_vsigmoid_1 cap_vsigmoid_backward cap_candidate_vsigmoid_backward same0 same1

#axiomsClean pairedAt17

#axiomsClean pairedStage17
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
