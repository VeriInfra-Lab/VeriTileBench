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

def widthOriginal1 (rows : Nat) : ComputeKernel :=
  let vfill_8_ptr : RegionName := "vfill_8"
  let vslice_scatter_8_ptr : RegionName := "vslice_scatter_8"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = tl.where(((r1_z >= $(0)) & (r1_z < $(37)) & ((r1_z - $(0)) % $(1) == $(0))), tl.load($(vfill_8_ptr) + ((r1_z - $(0)) % $(37)), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(vslice_scatter_8_ptr) + r1_z, r1_value)
  }

theorem widthOriginal1_exact : widthOriginal1 128=original1 := rfl

def runOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 37≤b "vfill_8") (fit : rows≤128) (out : rows≤b "vslice_scatter_8") :
    Safety.traceSafeList (model rest) b (widthOriginal1 rows).surfaceBody s := by
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_scatter_8" ∨ rows ≤ i) :
    (runOriginal1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal1]
  exact DenseRoundtrip.dense_frame rows "vslice_scatter_8" _ _ r i outside

#axiomsClean safeOriginal1
#axiomsClean frameOriginal1

def widthCandidate1 (rows : Nat) : ComputeKernel :=
  let candidate_vfill_8_ptr : RegionName := "candidate_vfill_8"
  let candidate_vslice_scatter_8_ptr : RegionName := "candidate_vslice_scatter_8"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = tl.where(((r1_z >= $(0)) & (r1_z < $(37)) & ((r1_z - $(0)) % $(1) == $(0))), tl.load($(candidate_vfill_8_ptr) + ((r1_z - $(0)) % $(37)), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(candidate_vslice_scatter_8_ptr) + r1_z, r1_value)
  }

theorem widthCandidate1_exact : widthCandidate1 128=candidate1 := rfl

def runCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 37≤b "candidate_vfill_8") (fit : rows≤128) (out : rows≤b "candidate_vslice_scatter_8") :
    Safety.traceSafeList (model rest) b (widthCandidate1 rows).surfaceBody s := by
  simp [widthCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_scatter_8" ∨ rows ≤ i) :
    (runCandidate1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate1]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_scatter_8" _ _ r i outside

#axiomsClean safeCandidate1
#axiomsClean frameCandidate1

theorem values1 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤128)
    (same0 : ∀ off, off<37 → s.mem "vfill_8" off=t.mem "candidate_vfill_8" off)
    (j : Fin rows) :
    (runOriginal1 rest rows s).val.mem "vslice_scatter_8" j.val =
      (runCandidate1 rest rows t).val.mem "candidate_vslice_scatter_8" j.val := by
  have inside := j.isLt
  simp only [runOriginal1,runCandidate1]
  rw [PointwiseScratch.dense_at rows "vslice_scatter_8" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_scatter_8" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values1

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written1 : RegionPair := ⟨"vslice_scatter_8","candidate_vslice_scatter_8",128⟩

attribute [local irreducible] runOriginal1 runCandidate1 in
theorem pairedAt1 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 128) (cap_vfill_8 : 37 ≤ limits "vfill_8") (cap_candidate_vfill_8 : 37 ≤ limits "candidate_vfill_8") (cap_vslice_scatter_8 : 128 ≤ limits "vslice_scatter_8") (cap_candidate_vslice_scatter_8 : 128 ≤ limits "candidate_vslice_scatter_8") (same0 : ∀ off, off < 37 → s.mem "vfill_8" off = t.mem "candidate_vfill_8" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal1 rows).surfaceBody (widthCandidate1 rows).surfaceBody
      ⟨"vslice_scatter_8","candidate_vslice_scatter_8",rows⟩ s t a b := by
  have leftSafe := safeOriginal1 rest rows s limits cap_vfill_8 fit (fit.trans cap_vslice_scatter_8)
  have rightSafe := safeCandidate1 rest rows t limits cap_candidate_vfill_8 fit (fit.trans cap_candidate_vslice_scatter_8)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal1 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate1 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_scatter_8" i=b.mem "candidate_vslice_scatter_8" i
    rw [ha,hb]
    exact values1 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal1 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate1 rest rows t r i outside

theorem pairedStage1 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vfill_8 : 37 ≤ limits "vfill_8") (cap_candidate_vfill_8 : 37 ≤ limits "candidate_vfill_8") (cap_vslice_scatter_8 : 128 ≤ limits "vslice_scatter_8") (cap_candidate_vslice_scatter_8 : 128 ≤ limits "candidate_vslice_scatter_8") (same0 : ∀ off, off < 37 → s.mem "vfill_8" off = t.mem "candidate_vfill_8" off) :
    ∃ a b, StageResult (model rest) limits original1.surfaceBody candidate1.surfaceBody written1 s t a b := by
  simpa only [widthOriginal1_exact,widthCandidate1_exact,written1] using
    pairedAt1 rest limits s t 128 (Nat.le_refl _) cap_vfill_8 cap_candidate_vfill_8 cap_vslice_scatter_8 cap_candidate_vslice_scatter_8 same0

#axiomsClean pairedAt1

#axiomsClean pairedStage1
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
