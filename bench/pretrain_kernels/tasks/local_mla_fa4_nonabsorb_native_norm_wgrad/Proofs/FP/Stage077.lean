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

def widthOriginal77 (rows : Nat) : ComputeKernel :=
  let vsoftmax_1_ptr : RegionName := "vsoftmax_1"
  let vto_copy_27_ptr : RegionName := "vto_copy_27"
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  triton {
    r77_z = tl.arange($(rows))
    r77_lane = tl.arange($(128))
    r77_row_values = tl.load($(vsoftmax_1_ptr) + ((((r77_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r77_z[:, None] / $(128)) % $(128)) * $(128)) + (r77_lane[None, :] % $(128))), dtype=tl.float32)
    r77_row_grad = tl.load($(vto_copy_27_ptr) + ((((r77_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r77_z[:, None] / $(128)) % $(128)) * $(128)) + (r77_lane[None, :] % $(128))), dtype=tl.float32)
    r77_weighted = r77_row_grad * r77_row_values
    r77_dot_grad = tl.sum(r77_weighted, axis=1)
    r77_value = (tl.load($(vto_copy_27_ptr) + ((((r77_z / $(16384)) % $(8)) * $(16384)) + (((r77_z / $(128)) % $(128)) * $(128)) + (r77_z % $(128))), dtype=tl.float32) - r77_dot_grad) * tl.load($(vsoftmax_1_ptr) + ((((r77_z / $(16384)) % $(8)) * $(16384)) + (((r77_z / $(128)) % $(128)) * $(128)) + (r77_z % $(128))), dtype=tl.float32)
    r77_value = r77_value.to(tl.float32)
    r77_value = tl.broadcast_to(r77_value, [$(rows)])
    tl.store($(vsoftmax_backward_data_ptr) + r77_z, r77_value)
  }

theorem widthOriginal77_exact : widthOriginal77 131072=original77 := rfl

def runOriginal77 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal77 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal77,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal77 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vsoftmax_1") (lower1 : 131072≤b "vto_copy_27") (fit : rows≤131072) (out : rows≤b "vsoftmax_backward_data") :
    Safety.traceSafeList (model rest) b (widthOriginal77 rows).surfaceBody s := by
  simp [widthOriginal77,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal77 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsoftmax_backward_data" ∨ rows ≤ i) :
    (runOriginal77 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal77]
  exact DenseRoundtrip.dense_frame rows "vsoftmax_backward_data" _ _ r i outside

#axiomsClean safeOriginal77
#axiomsClean frameOriginal77

def widthCandidate77 (rows : Nat) : ComputeKernel :=
  let candidate_vsoftmax_1_ptr : RegionName := "candidate_vsoftmax_1"
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  triton {
    r77_z = tl.arange($(rows))
    r77_lane = tl.arange($(128))
    r77_row_values = tl.load($(candidate_vsoftmax_1_ptr) + ((((r77_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r77_z[:, None] / $(128)) % $(128)) * $(128)) + (r77_lane[None, :] % $(128))), dtype=tl.float32)
    r77_row_grad = tl.load($(candidate_vto_copy_27_ptr) + ((((r77_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r77_z[:, None] / $(128)) % $(128)) * $(128)) + (r77_lane[None, :] % $(128))), dtype=tl.float32)
    r77_weighted = r77_row_grad * r77_row_values
    r77_dot_grad = tl.sum(r77_weighted, axis=1)
    r77_value = (tl.load($(candidate_vto_copy_27_ptr) + ((((r77_z / $(16384)) % $(8)) * $(16384)) + (((r77_z / $(128)) % $(128)) * $(128)) + (r77_z % $(128))), dtype=tl.float32) - r77_dot_grad) * tl.load($(candidate_vsoftmax_1_ptr) + ((((r77_z / $(16384)) % $(8)) * $(16384)) + (((r77_z / $(128)) % $(128)) * $(128)) + (r77_z % $(128))), dtype=tl.float32)
    r77_value = r77_value.to(tl.float32)
    r77_value = tl.broadcast_to(r77_value, [$(rows)])
    tl.store($(candidate_vsoftmax_backward_data_ptr) + r77_z, r77_value)
  }

theorem widthCandidate77_exact : widthCandidate77 131072=candidate77 := rfl

def runCandidate77 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate77 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate77,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate77 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vsoftmax_1") (lower1 : 131072≤b "candidate_vto_copy_27") (fit : rows≤131072) (out : rows≤b "candidate_vsoftmax_backward_data") :
    Safety.traceSafeList (model rest) b (widthCandidate77 rows).surfaceBody s := by
  simp [widthCandidate77,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate77 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsoftmax_backward_data" ∨ rows ≤ i) :
    (runCandidate77 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate77]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax_backward_data" _ _ r i outside

#axiomsClean safeCandidate77
#axiomsClean frameCandidate77

theorem values77 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vsoftmax_1" off=t.mem "candidate_vsoftmax_1" off) (same1 : ∀ off, off<131072 → s.mem "vto_copy_27" off=t.mem "candidate_vto_copy_27" off)
    (j : Fin rows) :
    (runOriginal77 rest rows s).val.mem "vsoftmax_backward_data" j.val =
      (runCandidate77 rest rows t).val.mem "candidate_vsoftmax_backward_data" j.val := by
  have inside := j.isLt
  simp only [runOriginal77,runCandidate77]
  rw [PointwiseScratch.dense_at rows "vsoftmax_backward_data" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsoftmax_backward_data" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values77

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written77 : RegionPair := ⟨"vsoftmax_backward_data","candidate_vsoftmax_backward_data",131072⟩

attribute [local irreducible] runOriginal77 runCandidate77 in
theorem pairedAt77 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vsoftmax_1 : 131072 ≤ limits "vsoftmax_1") (cap_vto_copy_27 : 131072 ≤ limits "vto_copy_27") (cap_candidate_vsoftmax_1 : 131072 ≤ limits "candidate_vsoftmax_1") (cap_candidate_vto_copy_27 : 131072 ≤ limits "candidate_vto_copy_27") (cap_vsoftmax_backward_data : 131072 ≤ limits "vsoftmax_backward_data") (cap_candidate_vsoftmax_backward_data : 131072 ≤ limits "candidate_vsoftmax_backward_data") (same0 : ∀ off, off < 131072 → s.mem "vsoftmax_1" off = t.mem "candidate_vsoftmax_1" off) (same1 : ∀ off, off < 131072 → s.mem "vto_copy_27" off = t.mem "candidate_vto_copy_27" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal77 rows).surfaceBody (widthCandidate77 rows).surfaceBody
      ⟨"vsoftmax_backward_data","candidate_vsoftmax_backward_data",rows⟩ s t a b := by
  have leftSafe := safeOriginal77 rest rows s limits cap_vsoftmax_1 cap_vto_copy_27 fit (fit.trans cap_vsoftmax_backward_data)
  have rightSafe := safeCandidate77 rest rows t limits cap_candidate_vsoftmax_1 cap_candidate_vto_copy_27 fit (fit.trans cap_candidate_vsoftmax_backward_data)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal77 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate77 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsoftmax_backward_data" i=b.mem "candidate_vsoftmax_backward_data" i
    rw [ha,hb]
    exact values77 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal77 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate77 rest rows t r i outside

theorem pairedStage77 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsoftmax_1 : 131072 ≤ limits "vsoftmax_1") (cap_vto_copy_27 : 131072 ≤ limits "vto_copy_27") (cap_candidate_vsoftmax_1 : 131072 ≤ limits "candidate_vsoftmax_1") (cap_candidate_vto_copy_27 : 131072 ≤ limits "candidate_vto_copy_27") (cap_vsoftmax_backward_data : 131072 ≤ limits "vsoftmax_backward_data") (cap_candidate_vsoftmax_backward_data : 131072 ≤ limits "candidate_vsoftmax_backward_data") (same0 : ∀ off, off < 131072 → s.mem "vsoftmax_1" off = t.mem "candidate_vsoftmax_1" off) (same1 : ∀ off, off < 131072 → s.mem "vto_copy_27" off = t.mem "candidate_vto_copy_27" off) :
    ∃ a b, StageResult (model rest) limits original77.surfaceBody candidate77.surfaceBody written77 s t a b := by
  simpa only [widthOriginal77_exact,widthCandidate77_exact,written77] using
    pairedAt77 rest limits s t 131072 (Nat.le_refl _) cap_vsoftmax_1 cap_vto_copy_27 cap_candidate_vsoftmax_1 cap_candidate_vto_copy_27 cap_vsoftmax_backward_data cap_candidate_vsoftmax_backward_data same0 same1

#axiomsClean pairedAt77

#axiomsClean pairedStage77
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
