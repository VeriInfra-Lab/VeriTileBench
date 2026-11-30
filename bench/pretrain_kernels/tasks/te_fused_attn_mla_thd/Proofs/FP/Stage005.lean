import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal5 (rows : Nat) : ComputeKernel :=
  let vslice_scatter_9_ptr : RegionName := "vslice_scatter_9"
  let vfill_10_ptr : RegionName := "vfill_10"
  let vslice_scatter_10_ptr : RegionName := "vslice_scatter_10"
  triton {
    r5_z = tl.arange($(rows))
    r5_value = tl.where(((r5_z >= $(64)) & (r5_z < $(91)) & ((r5_z - $(64)) % $(1) == $(0))), tl.load($(vfill_10_ptr) + ((r5_z - $(64)) % $(27)), dtype=tl.int64), tl.load($(vslice_scatter_9_ptr) + r5_z, dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(rows)])
    tl.store($(vslice_scatter_10_ptr) + r5_z, r5_value)
  }

theorem widthOriginal5_exact : widthOriginal5 128=original5 := rfl

def runOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal5 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 27≤b "vfill_10") (lower1 : 128≤b "vslice_scatter_9") (fit : rows≤128) (out : rows≤b "vslice_scatter_10") :
    Safety.traceSafeList (model rest) b (widthOriginal5 rows).surfaceBody s := by
  simp [widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_scatter_10" ∨ rows ≤ i) :
    (runOriginal5 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal5]
  exact DenseRoundtrip.dense_frame rows "vslice_scatter_10" _ _ r i outside

#axiomsClean safeOriginal5
#axiomsClean frameOriginal5

def widthCandidate5 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_scatter_9_ptr : RegionName := "candidate_vslice_scatter_9"
  let candidate_vfill_10_ptr : RegionName := "candidate_vfill_10"
  let candidate_vslice_scatter_10_ptr : RegionName := "candidate_vslice_scatter_10"
  triton {
    r5_z = tl.arange($(rows))
    r5_value = tl.where(((r5_z >= $(64)) & (r5_z < $(91)) & ((r5_z - $(64)) % $(1) == $(0))), tl.load($(candidate_vfill_10_ptr) + ((r5_z - $(64)) % $(27)), dtype=tl.int64), tl.load($(candidate_vslice_scatter_9_ptr) + r5_z, dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(rows)])
    tl.store($(candidate_vslice_scatter_10_ptr) + r5_z, r5_value)
  }

theorem widthCandidate5_exact : widthCandidate5 128=candidate5 := rfl

def runCandidate5 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate5 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate5 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 27≤b "candidate_vfill_10") (lower1 : 128≤b "candidate_vslice_scatter_9") (fit : rows≤128) (out : rows≤b "candidate_vslice_scatter_10") :
    Safety.traceSafeList (model rest) b (widthCandidate5 rows).surfaceBody s := by
  simp [widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate5 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_scatter_10" ∨ rows ≤ i) :
    (runCandidate5 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate5]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_scatter_10" _ _ r i outside

#axiomsClean safeCandidate5
#axiomsClean frameCandidate5

theorem values5 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤128)
    (same0 : ∀ off, off<27 → s.mem "vfill_10" off=t.mem "candidate_vfill_10" off) (same1 : ∀ off, off<128 → s.mem "vslice_scatter_9" off=t.mem "candidate_vslice_scatter_9" off)
    (j : Fin rows) :
    (runOriginal5 rest rows s).val.mem "vslice_scatter_10" j.val =
      (runCandidate5 rest rows t).val.mem "candidate_vslice_scatter_10" j.val := by
  have inside := j.isLt
  simp only [runOriginal5,runCandidate5]
  rw [PointwiseScratch.dense_at rows "vslice_scatter_10" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_scatter_10" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values5

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written5 : RegionPair := ⟨"vslice_scatter_10","candidate_vslice_scatter_10",128⟩

attribute [local irreducible] runOriginal5 runCandidate5 in
theorem pairedAt5 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 128) (cap_vfill_10 : 27 ≤ limits "vfill_10") (cap_vslice_scatter_9 : 128 ≤ limits "vslice_scatter_9") (cap_candidate_vfill_10 : 27 ≤ limits "candidate_vfill_10") (cap_candidate_vslice_scatter_9 : 128 ≤ limits "candidate_vslice_scatter_9") (cap_vslice_scatter_10 : 128 ≤ limits "vslice_scatter_10") (cap_candidate_vslice_scatter_10 : 128 ≤ limits "candidate_vslice_scatter_10") (same0 : ∀ off, off < 27 → s.mem "vfill_10" off = t.mem "candidate_vfill_10" off) (same1 : ∀ off, off < 128 → s.mem "vslice_scatter_9" off = t.mem "candidate_vslice_scatter_9" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal5 rows).surfaceBody (widthCandidate5 rows).surfaceBody
      ⟨"vslice_scatter_10","candidate_vslice_scatter_10",rows⟩ s t a b := by
  have leftSafe := safeOriginal5 rest rows s limits cap_vfill_10 cap_vslice_scatter_9 fit (fit.trans cap_vslice_scatter_10)
  have rightSafe := safeCandidate5 rest rows t limits cap_candidate_vfill_10 cap_candidate_vslice_scatter_9 fit (fit.trans cap_candidate_vslice_scatter_10)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal5 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate5 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_scatter_10" i=b.mem "candidate_vslice_scatter_10" i
    rw [ha,hb]
    exact values5 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal5 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate5 rest rows t r i outside

theorem pairedStage5 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vfill_10 : 27 ≤ limits "vfill_10") (cap_vslice_scatter_9 : 128 ≤ limits "vslice_scatter_9") (cap_candidate_vfill_10 : 27 ≤ limits "candidate_vfill_10") (cap_candidate_vslice_scatter_9 : 128 ≤ limits "candidate_vslice_scatter_9") (cap_vslice_scatter_10 : 128 ≤ limits "vslice_scatter_10") (cap_candidate_vslice_scatter_10 : 128 ≤ limits "candidate_vslice_scatter_10") (same0 : ∀ off, off < 27 → s.mem "vfill_10" off = t.mem "candidate_vfill_10" off) (same1 : ∀ off, off < 128 → s.mem "vslice_scatter_9" off = t.mem "candidate_vslice_scatter_9" off) :
    ∃ a b, StageResult (model rest) limits original5.surfaceBody candidate5.surfaceBody written5 s t a b := by
  simpa only [widthOriginal5_exact,widthCandidate5_exact,written5] using
    pairedAt5 rest limits s t 128 (Nat.le_refl _) cap_vfill_10 cap_vslice_scatter_9 cap_candidate_vfill_10 cap_candidate_vslice_scatter_9 cap_vslice_scatter_10 cap_candidate_vslice_scatter_10 same0 same1

#axiomsClean pairedAt5

#axiomsClean pairedStage5
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
