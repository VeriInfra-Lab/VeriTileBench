import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal13 (rows : Nat) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vsum_2_ptr : RegionName := "vsum_2"
  let vsigmoid_backward_ptr : RegionName := "vsigmoid_backward"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = (tl.load($(vsum_2_ptr) + ((((r13_z / $(16384)) % $(2)) * $(16384)) + (((r13_z / $(4)) % $(4096)) * $(4)) + (r13_z % $(4))), dtype=tl.float32) * tl.load($(vsigmoid_ptr) + ((((r13_z / $(16384)) % $(2)) * $(16384)) + (((r13_z / $(4)) % $(4096)) * $(4)) + (r13_z % $(4))), dtype=tl.float32) * ($(1) - tl.load($(vsigmoid_ptr) + ((((r13_z / $(16384)) % $(2)) * $(16384)) + (((r13_z / $(4)) % $(4096)) * $(4)) + (r13_z % $(4))), dtype=tl.float32)))
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(vsigmoid_backward_ptr) + r13_z, r13_value)
  }

theorem widthOriginal13_exact : widthOriginal13 32768=original13 := rfl

def runOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "vsum_2") (lower1 : 32768≤b "vsigmoid") (fit : rows≤32768) (out : rows≤b "vsigmoid_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal13 rows).surfaceBody s := by
  simp [widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsigmoid_backward" ∨ rows ≤ i) :
    (runOriginal13 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal13]
  exact DenseRoundtrip.dense_frame rows "vsigmoid_backward" _ _ r i outside

#axiomsClean safeOriginal13
#axiomsClean frameOriginal13

def widthCandidate13 (rows : Nat) : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vsigmoid_backward_ptr : RegionName := "candidate_vsigmoid_backward"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = (tl.load($(candidate_vsum_2_ptr) + ((((r13_z / $(16384)) % $(2)) * $(16384)) + (((r13_z / $(4)) % $(4096)) * $(4)) + (r13_z % $(4))), dtype=tl.float32) * tl.load($(candidate_vsigmoid_ptr) + ((((r13_z / $(16384)) % $(2)) * $(16384)) + (((r13_z / $(4)) % $(4096)) * $(4)) + (r13_z % $(4))), dtype=tl.float32) * ($(1) - tl.load($(candidate_vsigmoid_ptr) + ((((r13_z / $(16384)) % $(2)) * $(16384)) + (((r13_z / $(4)) % $(4096)) * $(4)) + (r13_z % $(4))), dtype=tl.float32)))
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(candidate_vsigmoid_backward_ptr) + r13_z, r13_value)
  }

theorem widthCandidate13_exact : widthCandidate13 32768=candidate13 := rfl

def runCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "candidate_vsum_2") (lower1 : 32768≤b "candidate_vsigmoid") (fit : rows≤32768) (out : rows≤b "candidate_vsigmoid_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate13 rows).surfaceBody s := by
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsigmoid_backward" ∨ rows ≤ i) :
    (runCandidate13 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate13]
  exact DenseRoundtrip.dense_frame rows "candidate_vsigmoid_backward" _ _ r i outside

#axiomsClean safeCandidate13
#axiomsClean frameCandidate13

theorem values13 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤32768)
    (same0 : ∀ off, off<32768 → s.mem "vsum_2" off=t.mem "candidate_vsum_2" off) (same1 : ∀ off, off<32768 → s.mem "vsigmoid" off=t.mem "candidate_vsigmoid" off)
    (j : Fin rows) :
    (runOriginal13 rest rows s).val.mem "vsigmoid_backward" j.val =
      (runCandidate13 rest rows t).val.mem "candidate_vsigmoid_backward" j.val := by
  have inside := j.isLt
  simp only [runOriginal13,runCandidate13]
  rw [PointwiseScratch.dense_at rows "vsigmoid_backward" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsigmoid_backward" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values13

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written13 : RegionPair := ⟨"vsigmoid_backward","candidate_vsigmoid_backward",32768⟩

attribute [local irreducible] runOriginal13 runCandidate13 in
theorem pairedAt13 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32768) (cap_vsum_2 : 32768 ≤ limits "vsum_2") (cap_vsigmoid : 32768 ≤ limits "vsigmoid") (cap_candidate_vsum_2 : 32768 ≤ limits "candidate_vsum_2") (cap_candidate_vsigmoid : 32768 ≤ limits "candidate_vsigmoid") (cap_vsigmoid_backward : 32768 ≤ limits "vsigmoid_backward") (cap_candidate_vsigmoid_backward : 32768 ≤ limits "candidate_vsigmoid_backward") (same0 : ∀ off, off < 32768 → s.mem "vsum_2" off = t.mem "candidate_vsum_2" off) (same1 : ∀ off, off < 32768 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal13 rows).surfaceBody (widthCandidate13 rows).surfaceBody
      ⟨"vsigmoid_backward","candidate_vsigmoid_backward",rows⟩ s t a b := by
  have leftSafe := safeOriginal13 rest rows s limits cap_vsum_2 cap_vsigmoid fit (fit.trans cap_vsigmoid_backward)
  have rightSafe := safeCandidate13 rest rows t limits cap_candidate_vsum_2 cap_candidate_vsigmoid fit (fit.trans cap_candidate_vsigmoid_backward)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal13 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate13 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsigmoid_backward" i=b.mem "candidate_vsigmoid_backward" i
    rw [ha,hb]
    exact values13 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal13 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate13 rest rows t r i outside

theorem pairedStage13 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_2 : 32768 ≤ limits "vsum_2") (cap_vsigmoid : 32768 ≤ limits "vsigmoid") (cap_candidate_vsum_2 : 32768 ≤ limits "candidate_vsum_2") (cap_candidate_vsigmoid : 32768 ≤ limits "candidate_vsigmoid") (cap_vsigmoid_backward : 32768 ≤ limits "vsigmoid_backward") (cap_candidate_vsigmoid_backward : 32768 ≤ limits "candidate_vsigmoid_backward") (same0 : ∀ off, off < 32768 → s.mem "vsum_2" off = t.mem "candidate_vsum_2" off) (same1 : ∀ off, off < 32768 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) :
    ∃ a b, StageResult (model rest) limits original13.surfaceBody candidate13.surfaceBody written13 s t a b := by
  simpa only [widthOriginal13_exact,widthCandidate13_exact,written13] using
    pairedAt13 rest limits s t 32768 (Nat.le_refl _) cap_vsum_2 cap_vsigmoid cap_candidate_vsum_2 cap_candidate_vsigmoid cap_vsigmoid_backward cap_candidate_vsigmoid_backward same0 same1

#axiomsClean pairedAt13

#axiomsClean pairedStage13
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
