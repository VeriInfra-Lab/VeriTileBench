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

def widthOriginal4 (rows : Nat) : ComputeKernel :=
  let vfill_10_ptr : RegionName := "vfill_10"
  triton {
    r4_z = tl.arange($(rows))
    r4_value = tl.full([], $(64), dtype=tl.int64)
    r4_value = tl.broadcast_to(r4_value, [$(rows)])
    tl.store($(vfill_10_ptr) + r4_z, r4_value)
  }

theorem widthOriginal4_exact : widthOriginal4 27=original4 := rfl

def runOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal4 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤27) (out : rows≤b "vfill_10") :
    Safety.traceSafeList (model rest) b (widthOriginal4 rows).surfaceBody s := by
  simp [widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vfill_10" ∨ rows ≤ i) :
    (runOriginal4 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal4]
  exact DenseRoundtrip.dense_frame rows "vfill_10" _ _ r i outside

#axiomsClean safeOriginal4
#axiomsClean frameOriginal4

def widthCandidate4 (rows : Nat) : ComputeKernel :=
  let candidate_vfill_10_ptr : RegionName := "candidate_vfill_10"
  triton {
    r4_z = tl.arange($(rows))
    r4_value = tl.full([], $(64), dtype=tl.int64)
    r4_value = tl.broadcast_to(r4_value, [$(rows)])
    tl.store($(candidate_vfill_10_ptr) + r4_z, r4_value)
  }

theorem widthCandidate4_exact : widthCandidate4 27=candidate4 := rfl

def runCandidate4 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate4 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate4 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤27) (out : rows≤b "candidate_vfill_10") :
    Safety.traceSafeList (model rest) b (widthCandidate4 rows).surfaceBody s := by
  simp [widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate4 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vfill_10" ∨ rows ≤ i) :
    (runCandidate4 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate4]
  exact DenseRoundtrip.dense_frame rows "candidate_vfill_10" _ _ r i outside

#axiomsClean safeCandidate4
#axiomsClean frameCandidate4

theorem values4 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤27)

    (j : Fin rows) :
    (runOriginal4 rest rows s).val.mem "vfill_10" j.val =
      (runCandidate4 rest rows t).val.mem "candidate_vfill_10" j.val := by
  have inside := j.isLt
  simp only [runOriginal4,runCandidate4]
  rw [PointwiseScratch.dense_at rows "vfill_10" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vfill_10" _ _ _ inside]
  try dsimp only
  try rfl

#axiomsClean values4

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written4 : RegionPair := ⟨"vfill_10","candidate_vfill_10",27⟩

attribute [local irreducible] runOriginal4 runCandidate4 in
theorem pairedAt4 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 27) (cap_vfill_10 : 27 ≤ limits "vfill_10") (cap_candidate_vfill_10 : 27 ≤ limits "candidate_vfill_10")  :
    ∃ a b, StageResult (model rest) limits (widthOriginal4 rows).surfaceBody (widthCandidate4 rows).surfaceBody
      ⟨"vfill_10","candidate_vfill_10",rows⟩ s t a b := by
  have leftSafe := safeOriginal4 rest rows s limits  fit (fit.trans cap_vfill_10)
  have rightSafe := safeCandidate4 rest rows t limits  fit (fit.trans cap_candidate_vfill_10)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal4 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate4 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vfill_10" i=b.mem "candidate_vfill_10" i
    rw [ha,hb]
    exact values4 rest rows s t fit  (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal4 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate4 rest rows t r i outside

theorem pairedStage4 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vfill_10 : 27 ≤ limits "vfill_10") (cap_candidate_vfill_10 : 27 ≤ limits "candidate_vfill_10")  :
    ∃ a b, StageResult (model rest) limits original4.surfaceBody candidate4.surfaceBody written4 s t a b := by
  simpa only [widthOriginal4_exact,widthCandidate4_exact,written4] using
    pairedAt4 rest limits s t 27 (Nat.le_refl _) cap_vfill_10 cap_candidate_vfill_10

#axiomsClean pairedAt4

#axiomsClean pairedStage4
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
