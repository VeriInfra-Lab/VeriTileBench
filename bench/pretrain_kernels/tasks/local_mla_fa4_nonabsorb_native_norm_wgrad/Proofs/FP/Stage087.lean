import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal87 (rows : Nat) : ComputeKernel :=
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vto_copy_29_ptr : RegionName := "vto_copy_29"
  let vsoftmax_backward_data_1_ptr : RegionName := "vsoftmax_backward_data_1"
  triton {
    r87_z = tl.arange($(rows))
    r87_lane = tl.arange($(128))
    r87_row_values = tl.load($(vsoftmax_ptr) + ((((r87_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r87_z[:, None] / $(128)) % $(128)) * $(128)) + (r87_lane[None, :] % $(128))), dtype=tl.float32)
    r87_row_grad = tl.load($(vto_copy_29_ptr) + ((((r87_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r87_z[:, None] / $(128)) % $(128)) * $(128)) + (r87_lane[None, :] % $(128))), dtype=tl.float32)
    r87_weighted = r87_row_grad * r87_row_values
    r87_dot_grad = tl.sum(r87_weighted, axis=1)
    r87_value = (tl.load($(vto_copy_29_ptr) + ((((r87_z / $(16384)) % $(8)) * $(16384)) + (((r87_z / $(128)) % $(128)) * $(128)) + (r87_z % $(128))), dtype=tl.float32) - r87_dot_grad) * tl.load($(vsoftmax_ptr) + ((((r87_z / $(16384)) % $(8)) * $(16384)) + (((r87_z / $(128)) % $(128)) * $(128)) + (r87_z % $(128))), dtype=tl.float32)
    r87_value = r87_value.to(tl.float32)
    r87_value = tl.broadcast_to(r87_value, [$(rows)])
    tl.store($(vsoftmax_backward_data_1_ptr) + r87_z, r87_value)
  }

theorem widthOriginal87_exact : widthOriginal87 131072=original87 := rfl

def runOriginal87 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal87 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal87 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vsoftmax") (lower1 : 131072≤b "vto_copy_29") (fit : rows≤131072) (out : rows≤b "vsoftmax_backward_data_1") :
    Safety.traceSafeList (model rest) b (widthOriginal87 rows).surfaceBody s := by
  simp [widthOriginal87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal87 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsoftmax_backward_data_1" ∨ rows ≤ i) :
    (runOriginal87 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal87]
  exact DenseRoundtrip.dense_frame rows "vsoftmax_backward_data_1" _ _ r i outside

#axiomsClean safeOriginal87
#axiomsClean frameOriginal87

def widthCandidate87 (rows : Nat) : ComputeKernel :=
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  let candidate_vto_copy_29_ptr : RegionName := "candidate_vto_copy_29"
  let candidate_vsoftmax_backward_data_1_ptr : RegionName := "candidate_vsoftmax_backward_data_1"
  triton {
    r87_z = tl.arange($(rows))
    r87_lane = tl.arange($(128))
    r87_row_values = tl.load($(candidate_vsoftmax_ptr) + ((((r87_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r87_z[:, None] / $(128)) % $(128)) * $(128)) + (r87_lane[None, :] % $(128))), dtype=tl.float32)
    r87_row_grad = tl.load($(candidate_vto_copy_29_ptr) + ((((r87_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r87_z[:, None] / $(128)) % $(128)) * $(128)) + (r87_lane[None, :] % $(128))), dtype=tl.float32)
    r87_weighted = r87_row_grad * r87_row_values
    r87_dot_grad = tl.sum(r87_weighted, axis=1)
    r87_value = (tl.load($(candidate_vto_copy_29_ptr) + ((((r87_z / $(16384)) % $(8)) * $(16384)) + (((r87_z / $(128)) % $(128)) * $(128)) + (r87_z % $(128))), dtype=tl.float32) - r87_dot_grad) * tl.load($(candidate_vsoftmax_ptr) + ((((r87_z / $(16384)) % $(8)) * $(16384)) + (((r87_z / $(128)) % $(128)) * $(128)) + (r87_z % $(128))), dtype=tl.float32)
    r87_value = r87_value.to(tl.float32)
    r87_value = tl.broadcast_to(r87_value, [$(rows)])
    tl.store($(candidate_vsoftmax_backward_data_1_ptr) + r87_z, r87_value)
  }

theorem widthCandidate87_exact : widthCandidate87 131072=candidate87 := rfl

def runCandidate87 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate87 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate87 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vsoftmax") (lower1 : 131072≤b "candidate_vto_copy_29") (fit : rows≤131072) (out : rows≤b "candidate_vsoftmax_backward_data_1") :
    Safety.traceSafeList (model rest) b (widthCandidate87 rows).surfaceBody s := by
  simp [widthCandidate87,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate87 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsoftmax_backward_data_1" ∨ rows ≤ i) :
    (runCandidate87 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate87]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax_backward_data_1" _ _ r i outside

#axiomsClean safeCandidate87
#axiomsClean frameCandidate87

theorem values87 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vsoftmax" off=t.mem "candidate_vsoftmax" off) (same1 : ∀ off, off<131072 → s.mem "vto_copy_29" off=t.mem "candidate_vto_copy_29" off)
    (j : Fin rows) :
    (runOriginal87 rest rows s).val.mem "vsoftmax_backward_data_1" j.val =
      (runCandidate87 rest rows t).val.mem "candidate_vsoftmax_backward_data_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal87,runCandidate87]
  rw [PointwiseScratch.dense_at rows "vsoftmax_backward_data_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsoftmax_backward_data_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values87

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written87 : RegionPair := ⟨"vsoftmax_backward_data_1","candidate_vsoftmax_backward_data_1",131072⟩

attribute [local irreducible] runOriginal87 runCandidate87 in
theorem pairedAt87 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vsoftmax : 131072 ≤ limits "vsoftmax") (cap_vto_copy_29 : 131072 ≤ limits "vto_copy_29") (cap_candidate_vsoftmax : 131072 ≤ limits "candidate_vsoftmax") (cap_candidate_vto_copy_29 : 131072 ≤ limits "candidate_vto_copy_29") (cap_vsoftmax_backward_data_1 : 131072 ≤ limits "vsoftmax_backward_data_1") (cap_candidate_vsoftmax_backward_data_1 : 131072 ≤ limits "candidate_vsoftmax_backward_data_1") (same0 : ∀ off, off < 131072 → s.mem "vsoftmax" off = t.mem "candidate_vsoftmax" off) (same1 : ∀ off, off < 131072 → s.mem "vto_copy_29" off = t.mem "candidate_vto_copy_29" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal87 rows).surfaceBody (widthCandidate87 rows).surfaceBody
      ⟨"vsoftmax_backward_data_1","candidate_vsoftmax_backward_data_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal87 rest rows s limits cap_vsoftmax cap_vto_copy_29 fit (fit.trans cap_vsoftmax_backward_data_1)
  have rightSafe := safeCandidate87 rest rows t limits cap_candidate_vsoftmax cap_candidate_vto_copy_29 fit (fit.trans cap_candidate_vsoftmax_backward_data_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal87 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate87 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsoftmax_backward_data_1" i=b.mem "candidate_vsoftmax_backward_data_1" i
    rw [ha,hb]
    exact values87 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal87 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate87 rest rows t r i outside

theorem pairedStage87 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsoftmax : 131072 ≤ limits "vsoftmax") (cap_vto_copy_29 : 131072 ≤ limits "vto_copy_29") (cap_candidate_vsoftmax : 131072 ≤ limits "candidate_vsoftmax") (cap_candidate_vto_copy_29 : 131072 ≤ limits "candidate_vto_copy_29") (cap_vsoftmax_backward_data_1 : 131072 ≤ limits "vsoftmax_backward_data_1") (cap_candidate_vsoftmax_backward_data_1 : 131072 ≤ limits "candidate_vsoftmax_backward_data_1") (same0 : ∀ off, off < 131072 → s.mem "vsoftmax" off = t.mem "candidate_vsoftmax" off) (same1 : ∀ off, off < 131072 → s.mem "vto_copy_29" off = t.mem "candidate_vto_copy_29" off) :
    ∃ a b, StageResult (model rest) limits original87.surfaceBody candidate87.surfaceBody written87 s t a b := by
  simpa only [widthOriginal87_exact,widthCandidate87_exact,written87] using
    pairedAt87 rest limits s t 131072 (Nat.le_refl _) cap_vsoftmax cap_vto_copy_29 cap_candidate_vsoftmax cap_candidate_vto_copy_29 cap_vsoftmax_backward_data_1 cap_candidate_vsoftmax_backward_data_1 same0 same1

#axiomsClean pairedAt87

#axiomsClean pairedStage87
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
