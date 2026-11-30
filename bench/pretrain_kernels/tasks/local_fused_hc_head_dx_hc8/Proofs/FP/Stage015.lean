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

def widthOriginal15 (rows : Nat) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vsum_2_ptr : RegionName := "vsum_2"
  let vsigmoid_backward_ptr : RegionName := "vsigmoid_backward"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = (tl.load($(vsum_2_ptr) + ((((r15_z / $(32768)) % $(2)) * $(32768)) + (((r15_z / $(8)) % $(4096)) * $(8)) + (r15_z % $(8))), dtype=tl.float32) * tl.load($(vsigmoid_ptr) + ((((r15_z / $(32768)) % $(2)) * $(32768)) + (((r15_z / $(8)) % $(4096)) * $(8)) + (r15_z % $(8))), dtype=tl.float32) * ($(1) - tl.load($(vsigmoid_ptr) + ((((r15_z / $(32768)) % $(2)) * $(32768)) + (((r15_z / $(8)) % $(4096)) * $(8)) + (r15_z % $(8))), dtype=tl.float32)))
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(vsigmoid_backward_ptr) + r15_z, r15_value)
  }

theorem widthOriginal15_exact : widthOriginal15 65536=original15 := rfl

def runOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vsum_2") (lower1 : 65536≤b "vsigmoid") (fit : rows≤65536) (out : rows≤b "vsigmoid_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal15 rows).surfaceBody s := by
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsigmoid_backward" ∨ rows ≤ i) :
    (runOriginal15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal15]
  exact DenseRoundtrip.dense_frame rows "vsigmoid_backward" _ _ r i outside

#axiomsClean safeOriginal15
#axiomsClean frameOriginal15

def widthCandidate15 (rows : Nat) : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vsigmoid_backward_ptr : RegionName := "candidate_vsigmoid_backward"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = (tl.load($(candidate_vsum_2_ptr) + ((((r15_z / $(32768)) % $(2)) * $(32768)) + (((r15_z / $(8)) % $(4096)) * $(8)) + (r15_z % $(8))), dtype=tl.float32) * tl.load($(candidate_vsigmoid_ptr) + ((((r15_z / $(32768)) % $(2)) * $(32768)) + (((r15_z / $(8)) % $(4096)) * $(8)) + (r15_z % $(8))), dtype=tl.float32) * ($(1) - tl.load($(candidate_vsigmoid_ptr) + ((((r15_z / $(32768)) % $(2)) * $(32768)) + (((r15_z / $(8)) % $(4096)) * $(8)) + (r15_z % $(8))), dtype=tl.float32)))
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(candidate_vsigmoid_backward_ptr) + r15_z, r15_value)
  }

theorem widthCandidate15_exact : widthCandidate15 65536=candidate15 := rfl

def runCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vsum_2") (lower1 : 65536≤b "candidate_vsigmoid") (fit : rows≤65536) (out : rows≤b "candidate_vsigmoid_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate15 rows).surfaceBody s := by
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsigmoid_backward" ∨ rows ≤ i) :
    (runCandidate15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate15]
  exact DenseRoundtrip.dense_frame rows "candidate_vsigmoid_backward" _ _ r i outside

#axiomsClean safeCandidate15
#axiomsClean frameCandidate15

theorem values15 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vsum_2" off=t.mem "candidate_vsum_2" off) (same1 : ∀ off, off<65536 → s.mem "vsigmoid" off=t.mem "candidate_vsigmoid" off)
    (j : Fin rows) :
    (runOriginal15 rest rows s).val.mem "vsigmoid_backward" j.val =
      (runCandidate15 rest rows t).val.mem "candidate_vsigmoid_backward" j.val := by
  have inside := j.isLt
  simp only [runOriginal15,runCandidate15]
  rw [PointwiseScratch.dense_at rows "vsigmoid_backward" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsigmoid_backward" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values15

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written15 : RegionPair := ⟨"vsigmoid_backward","candidate_vsigmoid_backward",65536⟩

attribute [local irreducible] runOriginal15 runCandidate15 in
theorem pairedAt15 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vsum_2 : 65536 ≤ limits "vsum_2") (cap_vsigmoid : 65536 ≤ limits "vsigmoid") (cap_candidate_vsum_2 : 65536 ≤ limits "candidate_vsum_2") (cap_candidate_vsigmoid : 65536 ≤ limits "candidate_vsigmoid") (cap_vsigmoid_backward : 65536 ≤ limits "vsigmoid_backward") (cap_candidate_vsigmoid_backward : 65536 ≤ limits "candidate_vsigmoid_backward") (same0 : ∀ off, off < 65536 → s.mem "vsum_2" off = t.mem "candidate_vsum_2" off) (same1 : ∀ off, off < 65536 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal15 rows).surfaceBody (widthCandidate15 rows).surfaceBody
      ⟨"vsigmoid_backward","candidate_vsigmoid_backward",rows⟩ s t a b := by
  have leftSafe := safeOriginal15 rest rows s limits cap_vsum_2 cap_vsigmoid fit (fit.trans cap_vsigmoid_backward)
  have rightSafe := safeCandidate15 rest rows t limits cap_candidate_vsum_2 cap_candidate_vsigmoid fit (fit.trans cap_candidate_vsigmoid_backward)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal15 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate15 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsigmoid_backward" i=b.mem "candidate_vsigmoid_backward" i
    rw [ha,hb]
    exact values15 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal15 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate15 rest rows t r i outside

theorem pairedStage15 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_2 : 65536 ≤ limits "vsum_2") (cap_vsigmoid : 65536 ≤ limits "vsigmoid") (cap_candidate_vsum_2 : 65536 ≤ limits "candidate_vsum_2") (cap_candidate_vsigmoid : 65536 ≤ limits "candidate_vsigmoid") (cap_vsigmoid_backward : 65536 ≤ limits "vsigmoid_backward") (cap_candidate_vsigmoid_backward : 65536 ≤ limits "candidate_vsigmoid_backward") (same0 : ∀ off, off < 65536 → s.mem "vsum_2" off = t.mem "candidate_vsum_2" off) (same1 : ∀ off, off < 65536 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) :
    ∃ a b, StageResult (model rest) limits original15.surfaceBody candidate15.surfaceBody written15 s t a b := by
  simpa only [widthOriginal15_exact,widthCandidate15_exact,written15] using
    pairedAt15 rest limits s t 65536 (Nat.le_refl _) cap_vsum_2 cap_vsigmoid cap_candidate_vsum_2 cap_candidate_vsigmoid cap_vsigmoid_backward cap_candidate_vsigmoid_backward same0 same1

#axiomsClean pairedAt15

#axiomsClean pairedStage15
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
