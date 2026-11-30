import bench.pretrain_kernels.tasks.local_fused_hc_pre_dbase.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDbase
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal20 (rows : Nat) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vsum_2_ptr : RegionName := "vsum_2"
  let vsigmoid_backward_1_ptr : RegionName := "vsigmoid_backward_1"
  triton {
    r20_z = tl.arange($(rows))
    r20_value = (tl.load($(vsum_2_ptr) + ((((r20_z / $(16384)) % $(2)) * $(16384)) + (((r20_z / $(4)) % $(4096)) * $(4)) + (r20_z % $(4))), dtype=tl.float32) * tl.load($(vsigmoid_ptr) + ((((r20_z / $(16384)) % $(2)) * $(16384)) + (((r20_z / $(4)) % $(4096)) * $(4)) + (r20_z % $(4))), dtype=tl.float32) * ($(1) - tl.load($(vsigmoid_ptr) + ((((r20_z / $(16384)) % $(2)) * $(16384)) + (((r20_z / $(4)) % $(4096)) * $(4)) + (r20_z % $(4))), dtype=tl.float32)))
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(vsigmoid_backward_1_ptr) + r20_z, r20_value)
  }

theorem widthOriginal20_exact : widthOriginal20 32768=original20 := rfl

def runOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal20 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "vsum_2") (lower1 : 32768≤b "vsigmoid") (fit : rows≤32768) (out : rows≤b "vsigmoid_backward_1") :
    Safety.traceSafeList (model rest) b (widthOriginal20 rows).surfaceBody s := by
  simp [widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsigmoid_backward_1" ∨ rows ≤ i) :
    (runOriginal20 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal20]
  exact DenseRoundtrip.dense_frame rows "vsigmoid_backward_1" _ _ r i outside

#axiomsClean safeOriginal20
#axiomsClean frameOriginal20

def widthCandidate20 (rows : Nat) : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vsigmoid_backward_1_ptr : RegionName := "candidate_vsigmoid_backward_1"
  triton {
    r20_z = tl.arange($(rows))
    r20_value = (tl.load($(candidate_vsum_2_ptr) + ((((r20_z / $(16384)) % $(2)) * $(16384)) + (((r20_z / $(4)) % $(4096)) * $(4)) + (r20_z % $(4))), dtype=tl.float32) * tl.load($(candidate_vsigmoid_ptr) + ((((r20_z / $(16384)) % $(2)) * $(16384)) + (((r20_z / $(4)) % $(4096)) * $(4)) + (r20_z % $(4))), dtype=tl.float32) * ($(1) - tl.load($(candidate_vsigmoid_ptr) + ((((r20_z / $(16384)) % $(2)) * $(16384)) + (((r20_z / $(4)) % $(4096)) * $(4)) + (r20_z % $(4))), dtype=tl.float32)))
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(candidate_vsigmoid_backward_1_ptr) + r20_z, r20_value)
  }

theorem widthCandidate20_exact : widthCandidate20 32768=candidate20 := rfl

def runCandidate20 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate20 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate20 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "candidate_vsum_2") (lower1 : 32768≤b "candidate_vsigmoid") (fit : rows≤32768) (out : rows≤b "candidate_vsigmoid_backward_1") :
    Safety.traceSafeList (model rest) b (widthCandidate20 rows).surfaceBody s := by
  simp [widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate20 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsigmoid_backward_1" ∨ rows ≤ i) :
    (runCandidate20 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate20]
  exact DenseRoundtrip.dense_frame rows "candidate_vsigmoid_backward_1" _ _ r i outside

#axiomsClean safeCandidate20
#axiomsClean frameCandidate20

theorem values20 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤32768)
    (same0 : ∀ off, off<32768 → s.mem "vsum_2" off=t.mem "candidate_vsum_2" off) (same1 : ∀ off, off<32768 → s.mem "vsigmoid" off=t.mem "candidate_vsigmoid" off)
    (j : Fin rows) :
    (runOriginal20 rest rows s).val.mem "vsigmoid_backward_1" j.val =
      (runCandidate20 rest rows t).val.mem "candidate_vsigmoid_backward_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal20,runCandidate20]
  rw [PointwiseScratch.dense_at rows "vsigmoid_backward_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsigmoid_backward_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values20

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDbase

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDbase
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written20 : RegionPair := ⟨"vsigmoid_backward_1","candidate_vsigmoid_backward_1",32768⟩

attribute [local irreducible] runOriginal20 runCandidate20 in
theorem pairedAt20 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32768) (cap_vsum_2 : 32768 ≤ limits "vsum_2") (cap_vsigmoid : 32768 ≤ limits "vsigmoid") (cap_candidate_vsum_2 : 32768 ≤ limits "candidate_vsum_2") (cap_candidate_vsigmoid : 32768 ≤ limits "candidate_vsigmoid") (cap_vsigmoid_backward_1 : 32768 ≤ limits "vsigmoid_backward_1") (cap_candidate_vsigmoid_backward_1 : 32768 ≤ limits "candidate_vsigmoid_backward_1") (same0 : ∀ off, off < 32768 → s.mem "vsum_2" off = t.mem "candidate_vsum_2" off) (same1 : ∀ off, off < 32768 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal20 rows).surfaceBody (widthCandidate20 rows).surfaceBody
      ⟨"vsigmoid_backward_1","candidate_vsigmoid_backward_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal20 rest rows s limits cap_vsum_2 cap_vsigmoid fit (fit.trans cap_vsigmoid_backward_1)
  have rightSafe := safeCandidate20 rest rows t limits cap_candidate_vsum_2 cap_candidate_vsigmoid fit (fit.trans cap_candidate_vsigmoid_backward_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal20 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate20 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsigmoid_backward_1" i=b.mem "candidate_vsigmoid_backward_1" i
    rw [ha,hb]
    exact values20 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal20 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate20 rest rows t r i outside

theorem pairedStage20 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_2 : 32768 ≤ limits "vsum_2") (cap_vsigmoid : 32768 ≤ limits "vsigmoid") (cap_candidate_vsum_2 : 32768 ≤ limits "candidate_vsum_2") (cap_candidate_vsigmoid : 32768 ≤ limits "candidate_vsigmoid") (cap_vsigmoid_backward_1 : 32768 ≤ limits "vsigmoid_backward_1") (cap_candidate_vsigmoid_backward_1 : 32768 ≤ limits "candidate_vsigmoid_backward_1") (same0 : ∀ off, off < 32768 → s.mem "vsum_2" off = t.mem "candidate_vsum_2" off) (same1 : ∀ off, off < 32768 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) :
    ∃ a b, StageResult (model rest) limits original20.surfaceBody candidate20.surfaceBody written20 s t a b := by
  simpa only [widthOriginal20_exact,widthCandidate20_exact,written20] using
    pairedAt20 rest limits s t 32768 (Nat.le_refl _) cap_vsum_2 cap_vsigmoid cap_candidate_vsum_2 cap_candidate_vsigmoid cap_vsigmoid_backward_1 cap_candidate_vsigmoid_backward_1 same0 same1

#axiomsClean pairedAt20

#axiomsClean pairedStage20
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDbase
