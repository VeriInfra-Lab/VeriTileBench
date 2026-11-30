import bench.pretrain_kernels.tasks.local_fused_hc_pre_dscale.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal20 (rows : Nat) : ComputeKernel :=
  let vsum_3_ptr : RegionName := "vsum_3"
  let vselect_backward_ptr : RegionName := "vselect_backward"
  triton {
    r20_z = tl.arange($(rows))
    r20_value = tl.where((r20_z == $(1)), tl.load($(vsum_3_ptr) + $(0), dtype=tl.float32), 0.0)
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(vselect_backward_ptr) + r20_z, r20_value)
  }

theorem widthOriginal20_exact : widthOriginal20 2=original20 := rfl

def runOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal20 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1≤b "vsum_3") (fit : rows≤2) (out : rows≤b "vselect_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal20 rows).surfaceBody s := by
  simp [widthOriginal20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vselect_backward" ∨ rows ≤ i) :
    (runOriginal20 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal20]
  exact DenseRoundtrip.dense_frame rows "vselect_backward" _ _ r i outside

#axiomsClean safeOriginal20
#axiomsClean frameOriginal20

def widthCandidate20 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vselect_backward_ptr : RegionName := "candidate_vselect_backward"
  triton {
    r20_z = tl.arange($(rows))
    r20_value = tl.where((r20_z == $(1)), tl.load($(candidate_vsum_3_ptr) + $(0), dtype=tl.float32), 0.0)
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(candidate_vselect_backward_ptr) + r20_z, r20_value)
  }

theorem widthCandidate20_exact : widthCandidate20 2=candidate20 := rfl

def runCandidate20 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate20 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate20 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1≤b "candidate_vsum_3") (fit : rows≤2) (out : rows≤b "candidate_vselect_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate20 rows).surfaceBody s := by
  simp [widthCandidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate20 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vselect_backward" ∨ rows ≤ i) :
    (runCandidate20 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate20]
  exact DenseRoundtrip.dense_frame rows "candidate_vselect_backward" _ _ r i outside

#axiomsClean safeCandidate20
#axiomsClean frameCandidate20

theorem values20 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤2)
    (same0 : ∀ off, off<1 → s.mem "vsum_3" off=t.mem "candidate_vsum_3" off)
    (j : Fin rows) :
    (runOriginal20 rest rows s).val.mem "vselect_backward" j.val =
      (runCandidate20 rest rows t).val.mem "candidate_vselect_backward" j.val := by
  have inside := j.isLt
  simp only [runOriginal20,runCandidate20]
  rw [PointwiseScratch.dense_at rows "vselect_backward" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vselect_backward" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values20

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written20 : RegionPair := ⟨"vselect_backward","candidate_vselect_backward",2⟩

attribute [local irreducible] runOriginal20 runCandidate20 in
theorem pairedAt20 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 2) (cap_vsum_3 : 1 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 1 ≤ limits "candidate_vsum_3") (cap_vselect_backward : 2 ≤ limits "vselect_backward") (cap_candidate_vselect_backward : 2 ≤ limits "candidate_vselect_backward") (same0 : ∀ off, off < 1 → s.mem "vsum_3" off = t.mem "candidate_vsum_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal20 rows).surfaceBody (widthCandidate20 rows).surfaceBody
      ⟨"vselect_backward","candidate_vselect_backward",rows⟩ s t a b := by
  have leftSafe := safeOriginal20 rest rows s limits cap_vsum_3 fit (fit.trans cap_vselect_backward)
  have rightSafe := safeCandidate20 rest rows t limits cap_candidate_vsum_3 fit (fit.trans cap_candidate_vselect_backward)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal20 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate20 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vselect_backward" i=b.mem "candidate_vselect_backward" i
    rw [ha,hb]
    exact values20 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal20 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate20 rest rows t r i outside

theorem pairedStage20 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_3 : 1 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 1 ≤ limits "candidate_vsum_3") (cap_vselect_backward : 2 ≤ limits "vselect_backward") (cap_candidate_vselect_backward : 2 ≤ limits "candidate_vselect_backward") (same0 : ∀ off, off < 1 → s.mem "vsum_3" off = t.mem "candidate_vsum_3" off) :
    ∃ a b, StageResult (model rest) limits original20.surfaceBody candidate20.surfaceBody written20 s t a b := by
  simpa only [widthOriginal20_exact,widthCandidate20_exact,written20] using
    pairedAt20 rest limits s t 2 (Nat.le_refl _) cap_vsum_3 cap_candidate_vsum_3 cap_vselect_backward cap_candidate_vselect_backward same0

#axiomsClean pairedAt20

#axiomsClean pairedStage20
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
