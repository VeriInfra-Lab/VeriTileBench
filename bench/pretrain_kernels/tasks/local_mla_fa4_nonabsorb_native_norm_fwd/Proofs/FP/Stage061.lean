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

def widthOriginal61 (rows : Nat) : ComputeKernel :=
  let vmasked_fill_2_ptr : RegionName := "vmasked_fill_2"
  let vsoftmax_ptr : RegionName := "vsoftmax"
  triton {
    r61_z = tl.arange($(rows))
    r61_lane = tl.arange($(128))
    r61_row_values = tl.load($(vmasked_fill_2_ptr) + ((((r61_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r61_z[:, None] / $(128)) % $(128)) * $(128)) + (r61_lane[None, :] % $(128))), dtype=tl.float32)
    r61_maximum = tl.max(r61_row_values, axis=1, keep_dims=true)
    r61_weights = tl.exp(r61_row_values - r61_maximum)
    r61_total = tl.sum(r61_weights, axis=1)
    r61_maximum = tl.max(r61_row_values, axis=1)
    r61_value = tl.exp(tl.load($(vmasked_fill_2_ptr) + ((((r61_z / $(16384)) % $(8)) * $(16384)) + (((r61_z / $(128)) % $(128)) * $(128)) + (r61_z % $(128))), dtype=tl.float32) - r61_maximum) / r61_total
    r61_value = r61_value.to(tl.float32)
    r61_value = tl.broadcast_to(r61_value, [$(rows)])
    tl.store($(vsoftmax_ptr) + r61_z, r61_value)
  }

theorem widthOriginal61_exact : widthOriginal61 131072=original61 := rfl

def runOriginal61 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal61 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal61 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vmasked_fill_2") (fit : rows≤131072) (out : rows≤b "vsoftmax") :
    Safety.traceSafeList (model rest) b (widthOriginal61 rows).surfaceBody s := by
  simp [widthOriginal61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal61 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsoftmax" ∨ rows ≤ i) :
    (runOriginal61 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal61]
  exact DenseRoundtrip.dense_frame rows "vsoftmax" _ _ r i outside

#axiomsClean safeOriginal61
#axiomsClean frameOriginal61

def widthCandidate61 (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_2_ptr : RegionName := "candidate_vmasked_fill_2"
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  triton {
    r61_z = tl.arange($(rows))
    r61_lane = tl.arange($(128))
    r61_row_values = tl.load($(candidate_vmasked_fill_2_ptr) + ((((r61_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r61_z[:, None] / $(128)) % $(128)) * $(128)) + (r61_lane[None, :] % $(128))), dtype=tl.float32)
    r61_maximum = tl.max(r61_row_values, axis=1, keep_dims=true)
    r61_weights = tl.exp(r61_row_values - r61_maximum)
    r61_total = tl.sum(r61_weights, axis=1)
    r61_maximum = tl.max(r61_row_values, axis=1)
    r61_value = tl.exp(tl.load($(candidate_vmasked_fill_2_ptr) + ((((r61_z / $(16384)) % $(8)) * $(16384)) + (((r61_z / $(128)) % $(128)) * $(128)) + (r61_z % $(128))), dtype=tl.float32) - r61_maximum) / r61_total
    r61_value = r61_value.to(tl.float32)
    r61_value = tl.broadcast_to(r61_value, [$(rows)])
    tl.store($(candidate_vsoftmax_ptr) + r61_z, r61_value)
  }

theorem widthCandidate61_exact : widthCandidate61 131072=candidate61 := rfl

def runCandidate61 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate61 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate61 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vmasked_fill_2") (fit : rows≤131072) (out : rows≤b "candidate_vsoftmax") :
    Safety.traceSafeList (model rest) b (widthCandidate61 rows).surfaceBody s := by
  simp [widthCandidate61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate61 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsoftmax" ∨ rows ≤ i) :
    (runCandidate61 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate61]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax" _ _ r i outside

#axiomsClean safeCandidate61
#axiomsClean frameCandidate61

theorem values61 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vmasked_fill_2" off=t.mem "candidate_vmasked_fill_2" off)
    (j : Fin rows) :
    (runOriginal61 rest rows s).val.mem "vsoftmax" j.val =
      (runCandidate61 rest rows t).val.mem "candidate_vsoftmax" j.val := by
  have inside := j.isLt
  simp only [runOriginal61,runCandidate61]
  rw [PointwiseScratch.dense_at rows "vsoftmax" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsoftmax" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values61

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written61 : RegionPair := ⟨"vsoftmax","candidate_vsoftmax",131072⟩

attribute [local irreducible] runOriginal61 runCandidate61 in
theorem pairedAt61 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vmasked_fill_2 : 131072 ≤ limits "vmasked_fill_2") (cap_candidate_vmasked_fill_2 : 131072 ≤ limits "candidate_vmasked_fill_2") (cap_vsoftmax : 131072 ≤ limits "vsoftmax") (cap_candidate_vsoftmax : 131072 ≤ limits "candidate_vsoftmax") (same0 : ∀ off, off < 131072 → s.mem "vmasked_fill_2" off = t.mem "candidate_vmasked_fill_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal61 rows).surfaceBody (widthCandidate61 rows).surfaceBody
      ⟨"vsoftmax","candidate_vsoftmax",rows⟩ s t a b := by
  have leftSafe := safeOriginal61 rest rows s limits cap_vmasked_fill_2 fit (fit.trans cap_vsoftmax)
  have rightSafe := safeCandidate61 rest rows t limits cap_candidate_vmasked_fill_2 fit (fit.trans cap_candidate_vsoftmax)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal61 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate61 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsoftmax" i=b.mem "candidate_vsoftmax" i
    rw [ha,hb]
    exact values61 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal61 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate61 rest rows t r i outside

theorem pairedStage61 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmasked_fill_2 : 131072 ≤ limits "vmasked_fill_2") (cap_candidate_vmasked_fill_2 : 131072 ≤ limits "candidate_vmasked_fill_2") (cap_vsoftmax : 131072 ≤ limits "vsoftmax") (cap_candidate_vsoftmax : 131072 ≤ limits "candidate_vsoftmax") (same0 : ∀ off, off < 131072 → s.mem "vmasked_fill_2" off = t.mem "candidate_vmasked_fill_2" off) :
    ∃ a b, StageResult (model rest) limits original61.surfaceBody candidate61.surfaceBody written61 s t a b := by
  simpa only [widthOriginal61_exact,widthCandidate61_exact,written61] using
    pairedAt61 rest limits s t 131072 (Nat.le_refl _) cap_vmasked_fill_2 cap_candidate_vmasked_fill_2 cap_vsoftmax cap_candidate_vsoftmax same0

#axiomsClean pairedAt61

#axiomsClean pairedStage61
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
