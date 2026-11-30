import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal100 (rows : Nat) : ComputeKernel :=
  let vselect_backward_ptr : RegionName := "vselect_backward"
  let vto_copy_31_ptr : RegionName := "vto_copy_31"
  triton {
    r100_z = tl.arange($(rows))
    r100_value = tl.load($(vselect_backward_ptr) + ((((r100_z / $(32768)) % $(2)) * $(32768)) + (((r100_z / $(256)) % $(128)) * $(256)) + (r100_z % $(256))), dtype=tl.bfloat16)
    r100_value = r100_value.to(tl.float32)
    r100_value = tl.broadcast_to(r100_value, [$(rows)])
    tl.store($(vto_copy_31_ptr) + r100_z, r100_value)
  }

theorem widthOriginal100_exact : widthOriginal100 65536=original100 := rfl

def runOriginal100 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal100 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal100,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal100 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vselect_backward") (fit : rows≤65536) (out : rows≤b "vto_copy_31") :
    Safety.traceSafeList (model rest) b (widthOriginal100 rows).surfaceBody s := by
  simp [widthOriginal100,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal100 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_31" ∨ rows ≤ i) :
    (runOriginal100 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal100]
  exact DenseRoundtrip.dense_frame rows "vto_copy_31" _ _ r i outside

#axiomsClean safeOriginal100
#axiomsClean frameOriginal100

def widthCandidate100 (rows : Nat) : ComputeKernel :=
  let candidate_vselect_backward_ptr : RegionName := "candidate_vselect_backward"
  let candidate_vto_copy_31_ptr : RegionName := "candidate_vto_copy_31"
  triton {
    r100_z = tl.arange($(rows))
    r100_value = tl.load($(candidate_vselect_backward_ptr) + ((((r100_z / $(32768)) % $(2)) * $(32768)) + (((r100_z / $(256)) % $(128)) * $(256)) + (r100_z % $(256))), dtype=tl.bfloat16)
    r100_value = r100_value.to(tl.float32)
    r100_value = tl.broadcast_to(r100_value, [$(rows)])
    tl.store($(candidate_vto_copy_31_ptr) + r100_z, r100_value)
  }

theorem widthCandidate100_exact : widthCandidate100 65536=candidate100 := rfl

def runCandidate100 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate100 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate100,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate100 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vselect_backward") (fit : rows≤65536) (out : rows≤b "candidate_vto_copy_31") :
    Safety.traceSafeList (model rest) b (widthCandidate100 rows).surfaceBody s := by
  simp [widthCandidate100,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate100 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_31" ∨ rows ≤ i) :
    (runCandidate100 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate100]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_31" _ _ r i outside

#axiomsClean safeCandidate100
#axiomsClean frameCandidate100

theorem values100 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vselect_backward" off=t.mem "candidate_vselect_backward" off)
    (j : Fin rows) :
    (runOriginal100 rest rows s).val.mem "vto_copy_31" j.val =
      (runCandidate100 rest rows t).val.mem "candidate_vto_copy_31" j.val := by
  have inside := j.isLt
  simp only [runOriginal100,runCandidate100]
  rw [PointwiseScratch.dense_at rows "vto_copy_31" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_31" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values100

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written100 : RegionPair := ⟨"vto_copy_31","candidate_vto_copy_31",65536⟩

attribute [local irreducible] runOriginal100 runCandidate100 in
theorem pairedAt100 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vselect_backward : 65536 ≤ limits "vselect_backward") (cap_candidate_vselect_backward : 65536 ≤ limits "candidate_vselect_backward") (cap_vto_copy_31 : 65536 ≤ limits "vto_copy_31") (cap_candidate_vto_copy_31 : 65536 ≤ limits "candidate_vto_copy_31") (same0 : ∀ off, off < 65536 → s.mem "vselect_backward" off = t.mem "candidate_vselect_backward" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal100 rows).surfaceBody (widthCandidate100 rows).surfaceBody
      ⟨"vto_copy_31","candidate_vto_copy_31",rows⟩ s t a b := by
  have leftSafe := safeOriginal100 rest rows s limits cap_vselect_backward fit (fit.trans cap_vto_copy_31)
  have rightSafe := safeCandidate100 rest rows t limits cap_candidate_vselect_backward fit (fit.trans cap_candidate_vto_copy_31)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal100 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate100 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_31" i=b.mem "candidate_vto_copy_31" i
    rw [ha,hb]
    exact values100 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal100 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate100 rest rows t r i outside

theorem pairedStage100 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vselect_backward : 65536 ≤ limits "vselect_backward") (cap_candidate_vselect_backward : 65536 ≤ limits "candidate_vselect_backward") (cap_vto_copy_31 : 65536 ≤ limits "vto_copy_31") (cap_candidate_vto_copy_31 : 65536 ≤ limits "candidate_vto_copy_31") (same0 : ∀ off, off < 65536 → s.mem "vselect_backward" off = t.mem "candidate_vselect_backward" off) :
    ∃ a b, StageResult (model rest) limits original100.surfaceBody candidate100.surfaceBody written100 s t a b := by
  simpa only [widthOriginal100_exact,widthCandidate100_exact,written100] using
    pairedAt100 rest limits s t 65536 (Nat.le_refl _) cap_vselect_backward cap_candidate_vselect_backward cap_vto_copy_31 cap_candidate_vto_copy_31 same0

#axiomsClean pairedAt100

#axiomsClean pairedStage100
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
