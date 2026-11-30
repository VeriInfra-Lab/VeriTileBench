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

def widthOriginal95 (rows : Nat) : ComputeKernel :=
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vslice_backward_3_ptr : RegionName := "vslice_backward_3"
  let vadd_9_ptr : RegionName := "vadd_9"
  triton {
    r95_z = tl.arange($(rows))
    r95_value = (tl.load($(vslice_backward_1_ptr) + ((((r95_z / $(1536)) % $(256)) * $(1536)) + (((r95_z / $(192)) % $(8)) * $(192)) + (r95_z % $(192))), dtype=tl.bfloat16) + tl.load($(vslice_backward_3_ptr) + ((((r95_z / $(1536)) % $(256)) * $(1536)) + (((r95_z / $(192)) % $(8)) * $(192)) + (r95_z % $(192))), dtype=tl.bfloat16))
    r95_value = r95_value.to(tl.bfloat16)
    r95_value = tl.broadcast_to(r95_value, [$(rows)])
    tl.store($(vadd_9_ptr) + r95_z, r95_value)
  }

theorem widthOriginal95_exact : widthOriginal95 393216=original95 := rfl

def runOriginal95 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal95 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal95,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal95 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vslice_backward_1") (lower1 : 393216≤b "vslice_backward_3") (fit : rows≤393216) (out : rows≤b "vadd_9") :
    Safety.traceSafeList (model rest) b (widthOriginal95 rows).surfaceBody s := by
  simp [widthOriginal95,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal95 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_9" ∨ rows ≤ i) :
    (runOriginal95 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal95]
  exact DenseRoundtrip.dense_frame rows "vadd_9" _ _ r i outside

#axiomsClean safeOriginal95
#axiomsClean frameOriginal95

def widthCandidate95 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  let candidate_vslice_backward_3_ptr : RegionName := "candidate_vslice_backward_3"
  let candidate_vadd_9_ptr : RegionName := "candidate_vadd_9"
  triton {
    r95_z = tl.arange($(rows))
    r95_value = (tl.load($(candidate_vslice_backward_1_ptr) + ((((r95_z / $(1536)) % $(256)) * $(1536)) + (((r95_z / $(192)) % $(8)) * $(192)) + (r95_z % $(192))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_3_ptr) + ((((r95_z / $(1536)) % $(256)) * $(1536)) + (((r95_z / $(192)) % $(8)) * $(192)) + (r95_z % $(192))), dtype=tl.bfloat16))
    r95_value = r95_value.to(tl.bfloat16)
    r95_value = tl.broadcast_to(r95_value, [$(rows)])
    tl.store($(candidate_vadd_9_ptr) + r95_z, r95_value)
  }

theorem widthCandidate95_exact : widthCandidate95 393216=candidate95 := rfl

def runCandidate95 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate95 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate95,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate95 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vslice_backward_1") (lower1 : 393216≤b "candidate_vslice_backward_3") (fit : rows≤393216) (out : rows≤b "candidate_vadd_9") :
    Safety.traceSafeList (model rest) b (widthCandidate95 rows).surfaceBody s := by
  simp [widthCandidate95,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate95 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_9" ∨ rows ≤ i) :
    (runCandidate95 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate95]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_9" _ _ r i outside

#axiomsClean safeCandidate95
#axiomsClean frameCandidate95

theorem values95 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<393216 → s.mem "vslice_backward_1" off=t.mem "candidate_vslice_backward_1" off) (same1 : ∀ off, off<393216 → s.mem "vslice_backward_3" off=t.mem "candidate_vslice_backward_3" off)
    (j : Fin rows) :
    (runOriginal95 rest rows s).val.mem "vadd_9" j.val =
      (runCandidate95 rest rows t).val.mem "candidate_vadd_9" j.val := by
  have inside := j.isLt
  simp only [runOriginal95,runCandidate95]
  rw [PointwiseScratch.dense_at rows "vadd_9" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_9" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values95

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written95 : RegionPair := ⟨"vadd_9","candidate_vadd_9",393216⟩

attribute [local irreducible] runOriginal95 runCandidate95 in
theorem pairedAt95 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vslice_backward_1 : 393216 ≤ limits "vslice_backward_1") (cap_vslice_backward_3 : 393216 ≤ limits "vslice_backward_3") (cap_candidate_vslice_backward_1 : 393216 ≤ limits "candidate_vslice_backward_1") (cap_candidate_vslice_backward_3 : 393216 ≤ limits "candidate_vslice_backward_3") (cap_vadd_9 : 393216 ≤ limits "vadd_9") (cap_candidate_vadd_9 : 393216 ≤ limits "candidate_vadd_9") (same0 : ∀ off, off < 393216 → s.mem "vslice_backward_1" off = t.mem "candidate_vslice_backward_1" off) (same1 : ∀ off, off < 393216 → s.mem "vslice_backward_3" off = t.mem "candidate_vslice_backward_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal95 rows).surfaceBody (widthCandidate95 rows).surfaceBody
      ⟨"vadd_9","candidate_vadd_9",rows⟩ s t a b := by
  have leftSafe := safeOriginal95 rest rows s limits cap_vslice_backward_1 cap_vslice_backward_3 fit (fit.trans cap_vadd_9)
  have rightSafe := safeCandidate95 rest rows t limits cap_candidate_vslice_backward_1 cap_candidate_vslice_backward_3 fit (fit.trans cap_candidate_vadd_9)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal95 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate95 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_9" i=b.mem "candidate_vadd_9" i
    rw [ha,hb]
    exact values95 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal95 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate95 rest rows t r i outside

theorem pairedStage95 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vslice_backward_1 : 393216 ≤ limits "vslice_backward_1") (cap_vslice_backward_3 : 393216 ≤ limits "vslice_backward_3") (cap_candidate_vslice_backward_1 : 393216 ≤ limits "candidate_vslice_backward_1") (cap_candidate_vslice_backward_3 : 393216 ≤ limits "candidate_vslice_backward_3") (cap_vadd_9 : 393216 ≤ limits "vadd_9") (cap_candidate_vadd_9 : 393216 ≤ limits "candidate_vadd_9") (same0 : ∀ off, off < 393216 → s.mem "vslice_backward_1" off = t.mem "candidate_vslice_backward_1" off) (same1 : ∀ off, off < 393216 → s.mem "vslice_backward_3" off = t.mem "candidate_vslice_backward_3" off) :
    ∃ a b, StageResult (model rest) limits original95.surfaceBody candidate95.surfaceBody written95 s t a b := by
  simpa only [widthOriginal95_exact,widthCandidate95_exact,written95] using
    pairedAt95 rest limits s t 393216 (Nat.le_refl _) cap_vslice_backward_1 cap_vslice_backward_3 cap_candidate_vslice_backward_1 cap_candidate_vslice_backward_3 cap_vadd_9 cap_candidate_vadd_9 same0 same1

#axiomsClean pairedAt95

#axiomsClean pairedStage95
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
