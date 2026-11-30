import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal2 (rows : Nat) : ComputeKernel :=
  let vpow_1_ptr : RegionName := "vpow_1"
  let vmean_ptr : RegionName := "vmean"
  triton {
    r2_z = tl.arange($(rows))
    r2_lane = tl.arange($(16384))
    r2_value = (tl.sum(tl.load($(vpow_1_ptr) + ((((r2_z[:, None] / $(4096)) % $(2)) * $(67108864)) + ((r2_z[:, None] % $(4096)) * $(16384)) + r2_lane[None, :]), dtype=tl.float32), axis=1) / 16384.0)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(vmean_ptr) + r2_z, r2_value)
  }

theorem widthOriginal2_exact : widthOriginal2 8192=original2 := rfl

def runOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal2 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "vpow_1") (fit : rows≤8192) (out : rows≤b "vmean") :
    Safety.traceSafeList (model rest) b (widthOriginal2 rows).surfaceBody s := by
  simp [widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmean" ∨ rows ≤ i) :
    (runOriginal2 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal2]
  exact DenseRoundtrip.dense_frame rows "vmean" _ _ r i outside

#axiomsClean safeOriginal2
#axiomsClean frameOriginal2

def widthCandidate2 (rows : Nat) : ComputeKernel :=
  let candidate_vpow_1_ptr : RegionName := "candidate_vpow_1"
  let candidate_vmean_ptr : RegionName := "candidate_vmean"
  triton {
    r2_z = tl.arange($(rows))
    r2_lane = tl.arange($(16384))
    r2_value = (tl.sum(tl.load($(candidate_vpow_1_ptr) + ((((r2_z[:, None] / $(4096)) % $(2)) * $(67108864)) + ((r2_z[:, None] % $(4096)) * $(16384)) + r2_lane[None, :]), dtype=tl.float32), axis=1) / 16384.0)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(candidate_vmean_ptr) + r2_z, r2_value)
  }

theorem widthCandidate2_exact : widthCandidate2 8192=candidate2 := rfl

def runCandidate2 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate2 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate2 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "candidate_vpow_1") (fit : rows≤8192) (out : rows≤b "candidate_vmean") :
    Safety.traceSafeList (model rest) b (widthCandidate2 rows).surfaceBody s := by
  simp [widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate2 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmean" ∨ rows ≤ i) :
    (runCandidate2 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate2]
  exact DenseRoundtrip.dense_frame rows "candidate_vmean" _ _ r i outside

#axiomsClean safeCandidate2
#axiomsClean frameCandidate2

theorem values2 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<134217728 → s.mem "vpow_1" off=t.mem "candidate_vpow_1" off)
    (j : Fin rows) :
    (runOriginal2 rest rows s).val.mem "vmean" j.val =
      (runCandidate2 rest rows t).val.mem "candidate_vmean" j.val := by
  have inside := j.isLt
  simp only [runOriginal2,runCandidate2]
  rw [PointwiseScratch.dense_at rows "vmean" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmean" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values2

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written2 : RegionPair := ⟨"vmean","candidate_vmean",8192⟩

attribute [local irreducible] runOriginal2 runCandidate2 in
theorem pairedAt2 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vpow_1 : 134217728 ≤ limits "vpow_1") (cap_candidate_vpow_1 : 134217728 ≤ limits "candidate_vpow_1") (cap_vmean : 8192 ≤ limits "vmean") (cap_candidate_vmean : 8192 ≤ limits "candidate_vmean") (same0 : ∀ off, off < 134217728 → s.mem "vpow_1" off = t.mem "candidate_vpow_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal2 rows).surfaceBody (widthCandidate2 rows).surfaceBody
      ⟨"vmean","candidate_vmean",rows⟩ s t a b := by
  have leftSafe := safeOriginal2 rest rows s limits cap_vpow_1 fit (fit.trans cap_vmean)
  have rightSafe := safeCandidate2 rest rows t limits cap_candidate_vpow_1 fit (fit.trans cap_candidate_vmean)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal2 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate2 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmean" i=b.mem "candidate_vmean" i
    rw [ha,hb]
    exact values2 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal2 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate2 rest rows t r i outside

theorem pairedStage2 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vpow_1 : 134217728 ≤ limits "vpow_1") (cap_candidate_vpow_1 : 134217728 ≤ limits "candidate_vpow_1") (cap_vmean : 8192 ≤ limits "vmean") (cap_candidate_vmean : 8192 ≤ limits "candidate_vmean") (same0 : ∀ off, off < 134217728 → s.mem "vpow_1" off = t.mem "candidate_vpow_1" off) :
    ∃ a b, StageResult (model rest) limits original2.surfaceBody candidate2.surfaceBody written2 s t a b := by
  simpa only [widthOriginal2_exact,widthCandidate2_exact,written2] using
    pairedAt2 rest limits s t 8192 (Nat.le_refl _) cap_vpow_1 cap_candidate_vpow_1 cap_vmean cap_candidate_vmean same0

#axiomsClean pairedAt2

#axiomsClean pairedStage2
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
