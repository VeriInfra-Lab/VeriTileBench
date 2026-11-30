import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal67 (rows : Nat) : ComputeKernel :=
  let vadd_7_ptr : RegionName := "vadd_7"
  triton {
    r67_z = tl.arange($(rows))
    r67_value = (tl.cast(r67_z, tl.int64) + tl.full([], $(128), dtype=tl.int64))
    r67_value = tl.broadcast_to(r67_value, [$(rows)])
    tl.store($(vadd_7_ptr) + r67_z, r67_value)
  }

theorem widthOriginal67_exact : widthOriginal67 128=original67 := rfl

def runOriginal67 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal67 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal67,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal67 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤128) (out : rows≤b "vadd_7") :
    Safety.traceSafeList (model rest) b (widthOriginal67 rows).surfaceBody s := by
  simp [widthOriginal67,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal67 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_7" ∨ rows ≤ i) :
    (runOriginal67 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal67]
  exact DenseRoundtrip.dense_frame rows "vadd_7" _ _ r i outside

#axiomsClean safeOriginal67
#axiomsClean frameOriginal67

def widthCandidate67 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_7_ptr : RegionName := "candidate_vadd_7"
  triton {
    r67_z = tl.arange($(rows))
    r67_value = (tl.cast(r67_z, tl.int64) + tl.full([], $(128), dtype=tl.int64))
    r67_value = tl.broadcast_to(r67_value, [$(rows)])
    tl.store($(candidate_vadd_7_ptr) + r67_z, r67_value)
  }

theorem widthCandidate67_exact : widthCandidate67 128=candidate67 := rfl

def runCandidate67 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate67 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate67,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate67 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤128) (out : rows≤b "candidate_vadd_7") :
    Safety.traceSafeList (model rest) b (widthCandidate67 rows).surfaceBody s := by
  simp [widthCandidate67,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate67 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_7" ∨ rows ≤ i) :
    (runCandidate67 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate67]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_7" _ _ r i outside

#axiomsClean safeCandidate67
#axiomsClean frameCandidate67

theorem values67 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤128)

    (j : Fin rows) :
    (runOriginal67 rest rows s).val.mem "vadd_7" j.val =
      (runCandidate67 rest rows t).val.mem "candidate_vadd_7" j.val := by
  have inside := j.isLt
  simp only [runOriginal67,runCandidate67]
  rw [PointwiseScratch.dense_at rows "vadd_7" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_7" _ _ _ inside]
  try dsimp only
  try rfl

#axiomsClean values67

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written67 : RegionPair := ⟨"vadd_7","candidate_vadd_7",128⟩

attribute [local irreducible] runOriginal67 runCandidate67 in
theorem pairedAt67 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 128) (cap_vadd_7 : 128 ≤ limits "vadd_7") (cap_candidate_vadd_7 : 128 ≤ limits "candidate_vadd_7")  :
    ∃ a b, StageResult (model rest) limits (widthOriginal67 rows).surfaceBody (widthCandidate67 rows).surfaceBody
      ⟨"vadd_7","candidate_vadd_7",rows⟩ s t a b := by
  have leftSafe := safeOriginal67 rest rows s limits  fit (fit.trans cap_vadd_7)
  have rightSafe := safeCandidate67 rest rows t limits  fit (fit.trans cap_candidate_vadd_7)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal67 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate67 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_7" i=b.mem "candidate_vadd_7" i
    rw [ha,hb]
    exact values67 rest rows s t fit  (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal67 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate67 rest rows t r i outside

theorem pairedStage67 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_7 : 128 ≤ limits "vadd_7") (cap_candidate_vadd_7 : 128 ≤ limits "candidate_vadd_7")  :
    ∃ a b, StageResult (model rest) limits original67.surfaceBody candidate67.surfaceBody written67 s t a b := by
  simpa only [widthOriginal67_exact,widthCandidate67_exact,written67] using
    pairedAt67 rest limits s t 128 (Nat.le_refl _) cap_vadd_7 cap_candidate_vadd_7

#axiomsClean pairedAt67

#axiomsClean pairedStage67
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
