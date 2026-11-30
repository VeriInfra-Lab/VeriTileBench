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

def widthOriginal9 (rows : Nat) : ComputeKernel :=
  let vge_2_ptr : RegionName := "vge_2"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = (tl.cast(((r9_z / $(128)) % $(128)), tl.int64) >= tl.cast((r9_z % $(128)), tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(vge_2_ptr) + r9_z, r9_value)
  }

theorem widthOriginal9_exact : widthOriginal9 16384=original9 := rfl

def runOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤16384) (out : rows≤b "vge_2") :
    Safety.traceSafeList (model rest) b (widthOriginal9 rows).surfaceBody s := by
  simp [widthOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vge_2" ∨ rows ≤ i) :
    (runOriginal9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal9]
  exact DenseRoundtrip.dense_frame rows "vge_2" _ _ r i outside

#axiomsClean safeOriginal9
#axiomsClean frameOriginal9

def widthCandidate9 (rows : Nat) : ComputeKernel :=
  let candidate_vge_2_ptr : RegionName := "candidate_vge_2"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = (tl.cast(((r9_z / $(128)) % $(128)), tl.int64) >= tl.cast((r9_z % $(128)), tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(candidate_vge_2_ptr) + r9_z, r9_value)
  }

theorem widthCandidate9_exact : widthCandidate9 16384=candidate9 := rfl

def runCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
     (fit : rows≤16384) (out : rows≤b "candidate_vge_2") :
    Safety.traceSafeList (model rest) b (widthCandidate9 rows).surfaceBody s := by
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vge_2" ∨ rows ≤ i) :
    (runCandidate9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate9]
  exact DenseRoundtrip.dense_frame rows "candidate_vge_2" _ _ r i outside

#axiomsClean safeCandidate9
#axiomsClean frameCandidate9

theorem values9 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤16384)

    (j : Fin rows) :
    (runOriginal9 rest rows s).val.mem "vge_2" j.val =
      (runCandidate9 rest rows t).val.mem "candidate_vge_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal9,runCandidate9]
  rw [PointwiseScratch.dense_at rows "vge_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vge_2" _ _ _ inside]
  try dsimp only
  try rfl

#axiomsClean values9

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written9 : RegionPair := ⟨"vge_2","candidate_vge_2",16384⟩

attribute [local irreducible] runOriginal9 runCandidate9 in
theorem pairedAt9 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16384) (cap_vge_2 : 16384 ≤ limits "vge_2") (cap_candidate_vge_2 : 16384 ≤ limits "candidate_vge_2")  :
    ∃ a b, StageResult (model rest) limits (widthOriginal9 rows).surfaceBody (widthCandidate9 rows).surfaceBody
      ⟨"vge_2","candidate_vge_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal9 rest rows s limits  fit (fit.trans cap_vge_2)
  have rightSafe := safeCandidate9 rest rows t limits  fit (fit.trans cap_candidate_vge_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal9 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate9 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vge_2" i=b.mem "candidate_vge_2" i
    rw [ha,hb]
    exact values9 rest rows s t fit  (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal9 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate9 rest rows t r i outside

theorem pairedStage9 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vge_2 : 16384 ≤ limits "vge_2") (cap_candidate_vge_2 : 16384 ≤ limits "candidate_vge_2")  :
    ∃ a b, StageResult (model rest) limits original9.surfaceBody candidate9.surfaceBody written9 s t a b := by
  simpa only [widthOriginal9_exact,widthCandidate9_exact,written9] using
    pairedAt9 rest limits s t 16384 (Nat.le_refl _) cap_vge_2 cap_candidate_vge_2

#axiomsClean pairedAt9

#axiomsClean pairedStage9
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
