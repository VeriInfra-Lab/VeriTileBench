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

def widthOriginal57 (rows : Nat) : ComputeKernel :=
  let vadd_6_ptr : RegionName := "vadd_6"
  triton {
    r57_z = tl.arange($(rows))
    r57_value = (tl.cast(r57_z, tl.int64) + tl.full([], $(128), dtype=tl.int64))
    r57_value = tl.broadcast_to(r57_value, [$(rows)])
    tl.store($(vadd_6_ptr) + r57_z, r57_value)
  }

theorem widthOriginal57_exact : widthOriginal57 128=original57 := rfl

def runOriginal57 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal57 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal57,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal57 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤128) (out : rows≤b "vadd_6") :
    Safety.traceSafeList (model rest) b (widthOriginal57 rows).surfaceBody s := by
  simp [widthOriginal57,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal57 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_6" ∨ rows ≤ i) :
    (runOriginal57 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal57]
  exact DenseRoundtrip.dense_frame rows "vadd_6" _ _ r i outside

#axiomsClean safeOriginal57
#axiomsClean frameOriginal57

def widthCandidate57 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  triton {
    r57_z = tl.arange($(rows))
    r57_value = (tl.cast(r57_z, tl.int64) + tl.full([], $(128), dtype=tl.int64))
    r57_value = tl.broadcast_to(r57_value, [$(rows)])
    tl.store($(candidate_vadd_6_ptr) + r57_z, r57_value)
  }

theorem widthCandidate57_exact : widthCandidate57 128=candidate57 := rfl

def runCandidate57 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate57 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate57,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate57 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤128) (out : rows≤b "candidate_vadd_6") :
    Safety.traceSafeList (model rest) b (widthCandidate57 rows).surfaceBody s := by
  simp [widthCandidate57,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate57 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_6" ∨ rows ≤ i) :
    (runCandidate57 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate57]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_6" _ _ r i outside

#axiomsClean safeCandidate57
#axiomsClean frameCandidate57

theorem values57 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤128)

    (j : Fin rows) :
    (runOriginal57 rest rows s).val.mem "vadd_6" j.val =
      (runCandidate57 rest rows t).val.mem "candidate_vadd_6" j.val := by
  have inside := j.isLt
  simp only [runOriginal57,runCandidate57]
  rw [PointwiseScratch.dense_at rows "vadd_6" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_6" _ _ _ inside]
  try dsimp only
  try rfl

#axiomsClean values57

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written57 : RegionPair := ⟨"vadd_6","candidate_vadd_6",128⟩

attribute [local irreducible] runOriginal57 runCandidate57 in
theorem pairedAt57 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 128) (cap_vadd_6 : 128 ≤ limits "vadd_6") (cap_candidate_vadd_6 : 128 ≤ limits "candidate_vadd_6")  :
    ∃ a b, StageResult (model rest) limits (widthOriginal57 rows).surfaceBody (widthCandidate57 rows).surfaceBody
      ⟨"vadd_6","candidate_vadd_6",rows⟩ s t a b := by
  have leftSafe := safeOriginal57 rest rows s limits  fit (fit.trans cap_vadd_6)
  have rightSafe := safeCandidate57 rest rows t limits  fit (fit.trans cap_candidate_vadd_6)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal57 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate57 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_6" i=b.mem "candidate_vadd_6" i
    rw [ha,hb]
    exact values57 rest rows s t fit  (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal57 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate57 rest rows t r i outside

theorem pairedStage57 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_6 : 128 ≤ limits "vadd_6") (cap_candidate_vadd_6 : 128 ≤ limits "candidate_vadd_6")  :
    ∃ a b, StageResult (model rest) limits original57.surfaceBody candidate57.surfaceBody written57 s t a b := by
  simpa only [widthOriginal57_exact,widthCandidate57_exact,written57] using
    pairedAt57 rest limits s t 128 (Nat.le_refl _) cap_vadd_6 cap_candidate_vadd_6

#axiomsClean pairedAt57

#axiomsClean pairedStage57
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
