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

def widthOriginal3 (rows : Nat) : ComputeKernel :=
  let vslice_scatter_8_ptr : RegionName := "vslice_scatter_8"
  let vfill_9_ptr : RegionName := "vfill_9"
  let vslice_scatter_9_ptr : RegionName := "vslice_scatter_9"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = tl.where(((r3_z >= $(37)) & (r3_z < $(64)) & ((r3_z - $(37)) % $(1) == $(0))), tl.load($(vfill_9_ptr) + ((r3_z - $(37)) % $(27)), dtype=tl.int64), tl.load($(vslice_scatter_8_ptr) + r3_z, dtype=tl.int64))
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(vslice_scatter_9_ptr) + r3_z, r3_value)
  }

theorem widthOriginal3_exact : widthOriginal3 128=original3 := rfl

def runOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 27≤b "vfill_9") (lower1 : 128≤b "vslice_scatter_8") (fit : rows≤128) (out : rows≤b "vslice_scatter_9") :
    Safety.traceSafeList (model rest) b (widthOriginal3 rows).surfaceBody s := by
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_scatter_9" ∨ rows ≤ i) :
    (runOriginal3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal3]
  exact DenseRoundtrip.dense_frame rows "vslice_scatter_9" _ _ r i outside

#axiomsClean safeOriginal3
#axiomsClean frameOriginal3

def widthCandidate3 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_scatter_8_ptr : RegionName := "candidate_vslice_scatter_8"
  let candidate_vfill_9_ptr : RegionName := "candidate_vfill_9"
  let candidate_vslice_scatter_9_ptr : RegionName := "candidate_vslice_scatter_9"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = tl.where(((r3_z >= $(37)) & (r3_z < $(64)) & ((r3_z - $(37)) % $(1) == $(0))), tl.load($(candidate_vfill_9_ptr) + ((r3_z - $(37)) % $(27)), dtype=tl.int64), tl.load($(candidate_vslice_scatter_8_ptr) + r3_z, dtype=tl.int64))
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(candidate_vslice_scatter_9_ptr) + r3_z, r3_value)
  }

theorem widthCandidate3_exact : widthCandidate3 128=candidate3 := rfl

def runCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 27≤b "candidate_vfill_9") (lower1 : 128≤b "candidate_vslice_scatter_8") (fit : rows≤128) (out : rows≤b "candidate_vslice_scatter_9") :
    Safety.traceSafeList (model rest) b (widthCandidate3 rows).surfaceBody s := by
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_scatter_9" ∨ rows ≤ i) :
    (runCandidate3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate3]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_scatter_9" _ _ r i outside

#axiomsClean safeCandidate3
#axiomsClean frameCandidate3

theorem values3 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤128)
    (same0 : ∀ off, off<27 → s.mem "vfill_9" off=t.mem "candidate_vfill_9" off) (same1 : ∀ off, off<128 → s.mem "vslice_scatter_8" off=t.mem "candidate_vslice_scatter_8" off)
    (j : Fin rows) :
    (runOriginal3 rest rows s).val.mem "vslice_scatter_9" j.val =
      (runCandidate3 rest rows t).val.mem "candidate_vslice_scatter_9" j.val := by
  have inside := j.isLt
  simp only [runOriginal3,runCandidate3]
  rw [PointwiseScratch.dense_at rows "vslice_scatter_9" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_scatter_9" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values3

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written3 : RegionPair := ⟨"vslice_scatter_9","candidate_vslice_scatter_9",128⟩

attribute [local irreducible] runOriginal3 runCandidate3 in
theorem pairedAt3 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 128) (cap_vfill_9 : 27 ≤ limits "vfill_9") (cap_vslice_scatter_8 : 128 ≤ limits "vslice_scatter_8") (cap_candidate_vfill_9 : 27 ≤ limits "candidate_vfill_9") (cap_candidate_vslice_scatter_8 : 128 ≤ limits "candidate_vslice_scatter_8") (cap_vslice_scatter_9 : 128 ≤ limits "vslice_scatter_9") (cap_candidate_vslice_scatter_9 : 128 ≤ limits "candidate_vslice_scatter_9") (same0 : ∀ off, off < 27 → s.mem "vfill_9" off = t.mem "candidate_vfill_9" off) (same1 : ∀ off, off < 128 → s.mem "vslice_scatter_8" off = t.mem "candidate_vslice_scatter_8" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal3 rows).surfaceBody (widthCandidate3 rows).surfaceBody
      ⟨"vslice_scatter_9","candidate_vslice_scatter_9",rows⟩ s t a b := by
  have leftSafe := safeOriginal3 rest rows s limits cap_vfill_9 cap_vslice_scatter_8 fit (fit.trans cap_vslice_scatter_9)
  have rightSafe := safeCandidate3 rest rows t limits cap_candidate_vfill_9 cap_candidate_vslice_scatter_8 fit (fit.trans cap_candidate_vslice_scatter_9)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal3 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate3 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_scatter_9" i=b.mem "candidate_vslice_scatter_9" i
    rw [ha,hb]
    exact values3 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal3 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate3 rest rows t r i outside

theorem pairedStage3 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vfill_9 : 27 ≤ limits "vfill_9") (cap_vslice_scatter_8 : 128 ≤ limits "vslice_scatter_8") (cap_candidate_vfill_9 : 27 ≤ limits "candidate_vfill_9") (cap_candidate_vslice_scatter_8 : 128 ≤ limits "candidate_vslice_scatter_8") (cap_vslice_scatter_9 : 128 ≤ limits "vslice_scatter_9") (cap_candidate_vslice_scatter_9 : 128 ≤ limits "candidate_vslice_scatter_9") (same0 : ∀ off, off < 27 → s.mem "vfill_9" off = t.mem "candidate_vfill_9" off) (same1 : ∀ off, off < 128 → s.mem "vslice_scatter_8" off = t.mem "candidate_vslice_scatter_8" off) :
    ∃ a b, StageResult (model rest) limits original3.surfaceBody candidate3.surfaceBody written3 s t a b := by
  simpa only [widthOriginal3_exact,widthCandidate3_exact,written3] using
    pairedAt3 rest limits s t 128 (Nat.le_refl _) cap_vfill_9 cap_vslice_scatter_8 cap_candidate_vfill_9 cap_candidate_vslice_scatter_8 cap_vslice_scatter_9 cap_candidate_vslice_scatter_9 same0 same1

#axiomsClean pairedAt3

#axiomsClean pairedStage3
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
