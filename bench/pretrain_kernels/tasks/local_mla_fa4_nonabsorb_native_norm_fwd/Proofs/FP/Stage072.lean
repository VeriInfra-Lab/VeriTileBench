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

def widthOriginal72 (rows : Nat) : ComputeKernel :=
  let vmasked_fill_3_ptr : RegionName := "vmasked_fill_3"
  let vsoftmax_1_ptr : RegionName := "vsoftmax_1"
  triton {
    r72_z = tl.arange($(rows))
    r72_lane = tl.arange($(128))
    r72_row_values = tl.load($(vmasked_fill_3_ptr) + ((((r72_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r72_z[:, None] / $(128)) % $(128)) * $(128)) + (r72_lane[None, :] % $(128))), dtype=tl.float32)
    r72_maximum = tl.max(r72_row_values, axis=1, keep_dims=true)
    r72_weights = tl.exp(r72_row_values - r72_maximum)
    r72_total = tl.sum(r72_weights, axis=1)
    r72_maximum = tl.max(r72_row_values, axis=1)
    r72_value = tl.exp(tl.load($(vmasked_fill_3_ptr) + ((((r72_z / $(16384)) % $(8)) * $(16384)) + (((r72_z / $(128)) % $(128)) * $(128)) + (r72_z % $(128))), dtype=tl.float32) - r72_maximum) / r72_total
    r72_value = r72_value.to(tl.float32)
    r72_value = tl.broadcast_to(r72_value, [$(rows)])
    tl.store($(vsoftmax_1_ptr) + r72_z, r72_value)
  }

theorem widthOriginal72_exact : widthOriginal72 131072=original72 := rfl

def runOriginal72 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal72 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal72,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal72 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vmasked_fill_3") (fit : rows≤131072) (out : rows≤b "vsoftmax_1") :
    Safety.traceSafeList (model rest) b (widthOriginal72 rows).surfaceBody s := by
  simp [widthOriginal72,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal72 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsoftmax_1" ∨ rows ≤ i) :
    (runOriginal72 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal72]
  exact DenseRoundtrip.dense_frame rows "vsoftmax_1" _ _ r i outside

#axiomsClean safeOriginal72
#axiomsClean frameOriginal72

def widthCandidate72 (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_3_ptr : RegionName := "candidate_vmasked_fill_3"
  let candidate_vsoftmax_1_ptr : RegionName := "candidate_vsoftmax_1"
  triton {
    r72_z = tl.arange($(rows))
    r72_lane = tl.arange($(128))
    r72_row_values = tl.load($(candidate_vmasked_fill_3_ptr) + ((((r72_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r72_z[:, None] / $(128)) % $(128)) * $(128)) + (r72_lane[None, :] % $(128))), dtype=tl.float32)
    r72_maximum = tl.max(r72_row_values, axis=1, keep_dims=true)
    r72_weights = tl.exp(r72_row_values - r72_maximum)
    r72_total = tl.sum(r72_weights, axis=1)
    r72_maximum = tl.max(r72_row_values, axis=1)
    r72_value = tl.exp(tl.load($(candidate_vmasked_fill_3_ptr) + ((((r72_z / $(16384)) % $(8)) * $(16384)) + (((r72_z / $(128)) % $(128)) * $(128)) + (r72_z % $(128))), dtype=tl.float32) - r72_maximum) / r72_total
    r72_value = r72_value.to(tl.float32)
    r72_value = tl.broadcast_to(r72_value, [$(rows)])
    tl.store($(candidate_vsoftmax_1_ptr) + r72_z, r72_value)
  }

theorem widthCandidate72_exact : widthCandidate72 131072=candidate72 := rfl

def runCandidate72 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate72 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate72,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate72 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vmasked_fill_3") (fit : rows≤131072) (out : rows≤b "candidate_vsoftmax_1") :
    Safety.traceSafeList (model rest) b (widthCandidate72 rows).surfaceBody s := by
  simp [widthCandidate72,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate72 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsoftmax_1" ∨ rows ≤ i) :
    (runCandidate72 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate72]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax_1" _ _ r i outside

#axiomsClean safeCandidate72
#axiomsClean frameCandidate72

theorem values72 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vmasked_fill_3" off=t.mem "candidate_vmasked_fill_3" off)
    (j : Fin rows) :
    (runOriginal72 rest rows s).val.mem "vsoftmax_1" j.val =
      (runCandidate72 rest rows t).val.mem "candidate_vsoftmax_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal72,runCandidate72]
  rw [PointwiseScratch.dense_at rows "vsoftmax_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsoftmax_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values72

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written72 : RegionPair := ⟨"vsoftmax_1","candidate_vsoftmax_1",131072⟩

attribute [local irreducible] runOriginal72 runCandidate72 in
theorem pairedAt72 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vmasked_fill_3 : 131072 ≤ limits "vmasked_fill_3") (cap_candidate_vmasked_fill_3 : 131072 ≤ limits "candidate_vmasked_fill_3") (cap_vsoftmax_1 : 131072 ≤ limits "vsoftmax_1") (cap_candidate_vsoftmax_1 : 131072 ≤ limits "candidate_vsoftmax_1") (same0 : ∀ off, off < 131072 → s.mem "vmasked_fill_3" off = t.mem "candidate_vmasked_fill_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal72 rows).surfaceBody (widthCandidate72 rows).surfaceBody
      ⟨"vsoftmax_1","candidate_vsoftmax_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal72 rest rows s limits cap_vmasked_fill_3 fit (fit.trans cap_vsoftmax_1)
  have rightSafe := safeCandidate72 rest rows t limits cap_candidate_vmasked_fill_3 fit (fit.trans cap_candidate_vsoftmax_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal72 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate72 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsoftmax_1" i=b.mem "candidate_vsoftmax_1" i
    rw [ha,hb]
    exact values72 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal72 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate72 rest rows t r i outside

theorem pairedStage72 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmasked_fill_3 : 131072 ≤ limits "vmasked_fill_3") (cap_candidate_vmasked_fill_3 : 131072 ≤ limits "candidate_vmasked_fill_3") (cap_vsoftmax_1 : 131072 ≤ limits "vsoftmax_1") (cap_candidate_vsoftmax_1 : 131072 ≤ limits "candidate_vsoftmax_1") (same0 : ∀ off, off < 131072 → s.mem "vmasked_fill_3" off = t.mem "candidate_vmasked_fill_3" off) :
    ∃ a b, StageResult (model rest) limits original72.surfaceBody candidate72.surfaceBody written72 s t a b := by
  simpa only [widthOriginal72_exact,widthCandidate72_exact,written72] using
    pairedAt72 rest limits s t 131072 (Nat.le_refl _) cap_vmasked_fill_3 cap_candidate_vmasked_fill_3 cap_vsoftmax_1 cap_candidate_vsoftmax_1 same0

#axiomsClean pairedAt72

#axiomsClean pairedStage72
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
