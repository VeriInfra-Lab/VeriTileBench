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

def widthOriginal0 (rows : Nat) : ComputeKernel :=
  let vfill_8_ptr : RegionName := "vfill_8"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.full([], $(0), dtype=tl.int64)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(vfill_8_ptr) + r0_z, r0_value)
  }

theorem widthOriginal0_exact : widthOriginal0 37=original0 := rfl

def runOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤37) (out : rows≤b "vfill_8") :
    Safety.traceSafeList (model rest) b (widthOriginal0 rows).surfaceBody s := by
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vfill_8" ∨ rows ≤ i) :
    (runOriginal0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal0]
  exact DenseRoundtrip.dense_frame rows "vfill_8" _ _ r i outside

#axiomsClean safeOriginal0
#axiomsClean frameOriginal0

def widthCandidate0 (rows : Nat) : ComputeKernel :=
  let candidate_vfill_8_ptr : RegionName := "candidate_vfill_8"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.full([], $(0), dtype=tl.int64)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(candidate_vfill_8_ptr) + r0_z, r0_value)
  }

theorem widthCandidate0_exact : widthCandidate0 37=candidate0 := rfl

def runCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤37) (out : rows≤b "candidate_vfill_8") :
    Safety.traceSafeList (model rest) b (widthCandidate0 rows).surfaceBody s := by
  simp [widthCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vfill_8" ∨ rows ≤ i) :
    (runCandidate0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate0]
  exact DenseRoundtrip.dense_frame rows "candidate_vfill_8" _ _ r i outside

#axiomsClean safeCandidate0
#axiomsClean frameCandidate0

theorem values0 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤37)

    (j : Fin rows) :
    (runOriginal0 rest rows s).val.mem "vfill_8" j.val =
      (runCandidate0 rest rows t).val.mem "candidate_vfill_8" j.val := by
  have inside := j.isLt
  simp only [runOriginal0,runCandidate0]
  rw [PointwiseScratch.dense_at rows "vfill_8" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vfill_8" _ _ _ inside]
  try dsimp only
  try rfl

#axiomsClean values0

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written0 : RegionPair := ⟨"vfill_8","candidate_vfill_8",37⟩

attribute [local irreducible] runOriginal0 runCandidate0 in
theorem pairedAt0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 37) (cap_vfill_8 : 37 ≤ limits "vfill_8") (cap_candidate_vfill_8 : 37 ≤ limits "candidate_vfill_8")  :
    ∃ a b, StageResult (model rest) limits (widthOriginal0 rows).surfaceBody (widthCandidate0 rows).surfaceBody
      ⟨"vfill_8","candidate_vfill_8",rows⟩ s t a b := by
  have leftSafe := safeOriginal0 rest rows s limits  fit (fit.trans cap_vfill_8)
  have rightSafe := safeCandidate0 rest rows t limits  fit (fit.trans cap_candidate_vfill_8)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal0 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate0 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vfill_8" i=b.mem "candidate_vfill_8" i
    rw [ha,hb]
    exact values0 rest rows s t fit  (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal0 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate0 rest rows t r i outside

theorem pairedStage0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vfill_8 : 37 ≤ limits "vfill_8") (cap_candidate_vfill_8 : 37 ≤ limits "candidate_vfill_8")  :
    ∃ a b, StageResult (model rest) limits original0.surfaceBody candidate0.surfaceBody written0 s t a b := by
  simpa only [widthOriginal0_exact,widthCandidate0_exact,written0] using
    pairedAt0 rest limits s t 37 (Nat.le_refl _) cap_vfill_8 cap_candidate_vfill_8

#axiomsClean pairedAt0

#axiomsClean pairedStage0
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
