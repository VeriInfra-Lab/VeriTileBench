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

def widthOriginal7 (rows : Nat) : ComputeKernel :=
  let vslice_scatter_10_ptr : RegionName := "vslice_scatter_10"
  let vfill_11_ptr : RegionName := "vfill_11"
  let vslice_scatter_11_ptr : RegionName := "vslice_scatter_11"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = tl.where(((r7_z >= $(91)) & (r7_z < $(128)) & ((r7_z - $(91)) % $(1) == $(0))), tl.load($(vfill_11_ptr) + ((r7_z - $(91)) % $(37)), dtype=tl.int64), tl.load($(vslice_scatter_10_ptr) + r7_z, dtype=tl.int64))
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(vslice_scatter_11_ptr) + r7_z, r7_value)
  }

theorem widthOriginal7_exact : widthOriginal7 128=original7 := rfl

def runOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 37≤b "vfill_11") (lower1 : 128≤b "vslice_scatter_10") (fit : rows≤128) (out : rows≤b "vslice_scatter_11") :
    Safety.traceSafeList (model rest) b (widthOriginal7 rows).surfaceBody s := by
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_scatter_11" ∨ rows ≤ i) :
    (runOriginal7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal7]
  exact DenseRoundtrip.dense_frame rows "vslice_scatter_11" _ _ r i outside

#axiomsClean safeOriginal7
#axiomsClean frameOriginal7

def widthCandidate7 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_scatter_10_ptr : RegionName := "candidate_vslice_scatter_10"
  let candidate_vfill_11_ptr : RegionName := "candidate_vfill_11"
  let candidate_vslice_scatter_11_ptr : RegionName := "candidate_vslice_scatter_11"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = tl.where(((r7_z >= $(91)) & (r7_z < $(128)) & ((r7_z - $(91)) % $(1) == $(0))), tl.load($(candidate_vfill_11_ptr) + ((r7_z - $(91)) % $(37)), dtype=tl.int64), tl.load($(candidate_vslice_scatter_10_ptr) + r7_z, dtype=tl.int64))
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(candidate_vslice_scatter_11_ptr) + r7_z, r7_value)
  }

theorem widthCandidate7_exact : widthCandidate7 128=candidate7 := rfl

def runCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 37≤b "candidate_vfill_11") (lower1 : 128≤b "candidate_vslice_scatter_10") (fit : rows≤128) (out : rows≤b "candidate_vslice_scatter_11") :
    Safety.traceSafeList (model rest) b (widthCandidate7 rows).surfaceBody s := by
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_scatter_11" ∨ rows ≤ i) :
    (runCandidate7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate7]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_scatter_11" _ _ r i outside

#axiomsClean safeCandidate7
#axiomsClean frameCandidate7

theorem values7 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤128)
    (same0 : ∀ off, off<37 → s.mem "vfill_11" off=t.mem "candidate_vfill_11" off) (same1 : ∀ off, off<128 → s.mem "vslice_scatter_10" off=t.mem "candidate_vslice_scatter_10" off)
    (j : Fin rows) :
    (runOriginal7 rest rows s).val.mem "vslice_scatter_11" j.val =
      (runCandidate7 rest rows t).val.mem "candidate_vslice_scatter_11" j.val := by
  have inside := j.isLt
  simp only [runOriginal7,runCandidate7]
  rw [PointwiseScratch.dense_at rows "vslice_scatter_11" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_scatter_11" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values7

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written7 : RegionPair := ⟨"vslice_scatter_11","candidate_vslice_scatter_11",128⟩

attribute [local irreducible] runOriginal7 runCandidate7 in
theorem pairedAt7 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 128) (cap_vfill_11 : 37 ≤ limits "vfill_11") (cap_vslice_scatter_10 : 128 ≤ limits "vslice_scatter_10") (cap_candidate_vfill_11 : 37 ≤ limits "candidate_vfill_11") (cap_candidate_vslice_scatter_10 : 128 ≤ limits "candidate_vslice_scatter_10") (cap_vslice_scatter_11 : 128 ≤ limits "vslice_scatter_11") (cap_candidate_vslice_scatter_11 : 128 ≤ limits "candidate_vslice_scatter_11") (same0 : ∀ off, off < 37 → s.mem "vfill_11" off = t.mem "candidate_vfill_11" off) (same1 : ∀ off, off < 128 → s.mem "vslice_scatter_10" off = t.mem "candidate_vslice_scatter_10" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal7 rows).surfaceBody (widthCandidate7 rows).surfaceBody
      ⟨"vslice_scatter_11","candidate_vslice_scatter_11",rows⟩ s t a b := by
  have leftSafe := safeOriginal7 rest rows s limits cap_vfill_11 cap_vslice_scatter_10 fit (fit.trans cap_vslice_scatter_11)
  have rightSafe := safeCandidate7 rest rows t limits cap_candidate_vfill_11 cap_candidate_vslice_scatter_10 fit (fit.trans cap_candidate_vslice_scatter_11)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal7 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate7 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_scatter_11" i=b.mem "candidate_vslice_scatter_11" i
    rw [ha,hb]
    exact values7 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal7 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate7 rest rows t r i outside

theorem pairedStage7 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vfill_11 : 37 ≤ limits "vfill_11") (cap_vslice_scatter_10 : 128 ≤ limits "vslice_scatter_10") (cap_candidate_vfill_11 : 37 ≤ limits "candidate_vfill_11") (cap_candidate_vslice_scatter_10 : 128 ≤ limits "candidate_vslice_scatter_10") (cap_vslice_scatter_11 : 128 ≤ limits "vslice_scatter_11") (cap_candidate_vslice_scatter_11 : 128 ≤ limits "candidate_vslice_scatter_11") (same0 : ∀ off, off < 37 → s.mem "vfill_11" off = t.mem "candidate_vfill_11" off) (same1 : ∀ off, off < 128 → s.mem "vslice_scatter_10" off = t.mem "candidate_vslice_scatter_10" off) :
    ∃ a b, StageResult (model rest) limits original7.surfaceBody candidate7.surfaceBody written7 s t a b := by
  simpa only [widthOriginal7_exact,widthCandidate7_exact,written7] using
    pairedAt7 rest limits s t 128 (Nat.le_refl _) cap_vfill_11 cap_vslice_scatter_10 cap_candidate_vfill_11 cap_candidate_vslice_scatter_10 cap_vslice_scatter_11 cap_candidate_vslice_scatter_11 same0 same1

#axiomsClean pairedAt7

#axiomsClean pairedStage7
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
