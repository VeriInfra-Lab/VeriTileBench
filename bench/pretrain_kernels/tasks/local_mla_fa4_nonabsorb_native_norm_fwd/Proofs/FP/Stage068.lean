import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal68 (rows : Nat) : ComputeKernel :=
  let vadd_7_ptr : RegionName := "vadd_7"
  triton {
    r68_z = tl.arange($(rows))
    r68_value = (tl.cast(r68_z, tl.int64) + tl.full([], $(128), dtype=tl.int64))
    r68_value = tl.broadcast_to(r68_value, [$(rows)])
    tl.store($(vadd_7_ptr) + r68_z, r68_value)
  }

theorem widthOriginal68_exact : widthOriginal68 128=original68 := rfl

def runOriginal68 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal68 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal68,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal68 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤128) (out : rows≤b "vadd_7") :
    Safety.traceSafeList (model rest) b (widthOriginal68 rows).surfaceBody s := by
  simp [widthOriginal68,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal68 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_7" ∨ rows ≤ i) :
    (runOriginal68 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal68]
  exact DenseRoundtrip.dense_frame rows "vadd_7" _ _ r i outside

#axiomsClean safeOriginal68
#axiomsClean frameOriginal68

def widthCandidate68 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_7_ptr : RegionName := "candidate_vadd_7"
  triton {
    r68_z = tl.arange($(rows))
    r68_value = (tl.cast(r68_z, tl.int64) + tl.full([], $(128), dtype=tl.int64))
    r68_value = tl.broadcast_to(r68_value, [$(rows)])
    tl.store($(candidate_vadd_7_ptr) + r68_z, r68_value)
  }

theorem widthCandidate68_exact : widthCandidate68 128=candidate68 := rfl

def runCandidate68 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate68 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate68,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate68 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤128) (out : rows≤b "candidate_vadd_7") :
    Safety.traceSafeList (model rest) b (widthCandidate68 rows).surfaceBody s := by
  simp [widthCandidate68,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate68 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_7" ∨ rows ≤ i) :
    (runCandidate68 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate68]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_7" _ _ r i outside

#axiomsClean safeCandidate68
#axiomsClean frameCandidate68

theorem values68 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤128)

    (j : Fin rows) :
    (runOriginal68 rest rows s).val.mem "vadd_7" j.val =
      (runCandidate68 rest rows t).val.mem "candidate_vadd_7" j.val := by
  have inside := j.isLt
  simp only [runOriginal68,runCandidate68]
  rw [PointwiseScratch.dense_at rows "vadd_7" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_7" _ _ _ inside]
  try dsimp only
  try rfl

#axiomsClean values68

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written68 : RegionPair := ⟨"vadd_7","candidate_vadd_7",128⟩

attribute [local irreducible] runOriginal68 runCandidate68 in
theorem pairedAt68 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 128) (cap_vadd_7 : 128 ≤ limits "vadd_7") (cap_candidate_vadd_7 : 128 ≤ limits "candidate_vadd_7")  :
    ∃ a b, StageResult (model rest) limits (widthOriginal68 rows).surfaceBody (widthCandidate68 rows).surfaceBody
      ⟨"vadd_7","candidate_vadd_7",rows⟩ s t a b := by
  have leftSafe := safeOriginal68 rest rows s limits  fit (fit.trans cap_vadd_7)
  have rightSafe := safeCandidate68 rest rows t limits  fit (fit.trans cap_candidate_vadd_7)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal68 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate68 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_7" i=b.mem "candidate_vadd_7" i
    rw [ha,hb]
    exact values68 rest rows s t fit  (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal68 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate68 rest rows t r i outside

theorem pairedStage68 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_7 : 128 ≤ limits "vadd_7") (cap_candidate_vadd_7 : 128 ≤ limits "candidate_vadd_7")  :
    ∃ a b, StageResult (model rest) limits original68.surfaceBody candidate68.surfaceBody written68 s t a b := by
  simpa only [widthOriginal68_exact,widthCandidate68_exact,written68] using
    pairedAt68 rest limits s t 128 (Nat.le_refl _) cap_vadd_7 cap_candidate_vadd_7

#axiomsClean pairedAt68

#axiomsClean pairedStage68
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
