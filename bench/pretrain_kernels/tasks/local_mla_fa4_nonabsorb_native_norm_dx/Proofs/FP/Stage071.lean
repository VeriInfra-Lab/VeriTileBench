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

def widthOriginal71 (rows : Nat) : ComputeKernel :=
  let vmasked_fill_3_ptr : RegionName := "vmasked_fill_3"
  let vsoftmax_1_ptr : RegionName := "vsoftmax_1"
  triton {
    r71_z = tl.arange($(rows))
    r71_lane = tl.arange($(128))
    r71_row_values = tl.load($(vmasked_fill_3_ptr) + ((((r71_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r71_z[:, None] / $(128)) % $(128)) * $(128)) + (r71_lane[None, :] % $(128))), dtype=tl.float32)
    r71_maximum = tl.max(r71_row_values, axis=1, keep_dims=true)
    r71_weights = tl.exp(r71_row_values - r71_maximum)
    r71_total = tl.sum(r71_weights, axis=1)
    r71_maximum = tl.max(r71_row_values, axis=1)
    r71_value = tl.exp(tl.load($(vmasked_fill_3_ptr) + ((((r71_z / $(16384)) % $(8)) * $(16384)) + (((r71_z / $(128)) % $(128)) * $(128)) + (r71_z % $(128))), dtype=tl.float32) - r71_maximum) / r71_total
    r71_value = r71_value.to(tl.float32)
    r71_value = tl.broadcast_to(r71_value, [$(rows)])
    tl.store($(vsoftmax_1_ptr) + r71_z, r71_value)
  }

theorem widthOriginal71_exact : widthOriginal71 131072=original71 := rfl

def runOriginal71 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal71 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal71,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal71 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vmasked_fill_3") (fit : rows≤131072) (out : rows≤b "vsoftmax_1") :
    Safety.traceSafeList (model rest) b (widthOriginal71 rows).surfaceBody s := by
  simp [widthOriginal71,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal71 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsoftmax_1" ∨ rows ≤ i) :
    (runOriginal71 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal71]
  exact DenseRoundtrip.dense_frame rows "vsoftmax_1" _ _ r i outside

#axiomsClean safeOriginal71
#axiomsClean frameOriginal71

def widthCandidate71 (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_3_ptr : RegionName := "candidate_vmasked_fill_3"
  let candidate_vsoftmax_1_ptr : RegionName := "candidate_vsoftmax_1"
  triton {
    r71_z = tl.arange($(rows))
    r71_lane = tl.arange($(128))
    r71_row_values = tl.load($(candidate_vmasked_fill_3_ptr) + ((((r71_z[:, None] / $(16384)) % $(8)) * $(16384)) + (((r71_z[:, None] / $(128)) % $(128)) * $(128)) + (r71_lane[None, :] % $(128))), dtype=tl.float32)
    r71_maximum = tl.max(r71_row_values, axis=1, keep_dims=true)
    r71_weights = tl.exp(r71_row_values - r71_maximum)
    r71_total = tl.sum(r71_weights, axis=1)
    r71_maximum = tl.max(r71_row_values, axis=1)
    r71_value = tl.exp(tl.load($(candidate_vmasked_fill_3_ptr) + ((((r71_z / $(16384)) % $(8)) * $(16384)) + (((r71_z / $(128)) % $(128)) * $(128)) + (r71_z % $(128))), dtype=tl.float32) - r71_maximum) / r71_total
    r71_value = r71_value.to(tl.float32)
    r71_value = tl.broadcast_to(r71_value, [$(rows)])
    tl.store($(candidate_vsoftmax_1_ptr) + r71_z, r71_value)
  }

theorem widthCandidate71_exact : widthCandidate71 131072=candidate71 := rfl

def runCandidate71 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate71 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate71,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate71 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vmasked_fill_3") (fit : rows≤131072) (out : rows≤b "candidate_vsoftmax_1") :
    Safety.traceSafeList (model rest) b (widthCandidate71 rows).surfaceBody s := by
  simp [widthCandidate71,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate71 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsoftmax_1" ∨ rows ≤ i) :
    (runCandidate71 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate71]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax_1" _ _ r i outside

#axiomsClean safeCandidate71
#axiomsClean frameCandidate71

theorem values71 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vmasked_fill_3" off=t.mem "candidate_vmasked_fill_3" off)
    (j : Fin rows) :
    (runOriginal71 rest rows s).val.mem "vsoftmax_1" j.val =
      (runCandidate71 rest rows t).val.mem "candidate_vsoftmax_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal71,runCandidate71]
  rw [PointwiseScratch.dense_at rows "vsoftmax_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsoftmax_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values71

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written71 : RegionPair := ⟨"vsoftmax_1","candidate_vsoftmax_1",131072⟩

attribute [local irreducible] runOriginal71 runCandidate71 in
theorem pairedAt71 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vmasked_fill_3 : 131072 ≤ limits "vmasked_fill_3") (cap_candidate_vmasked_fill_3 : 131072 ≤ limits "candidate_vmasked_fill_3") (cap_vsoftmax_1 : 131072 ≤ limits "vsoftmax_1") (cap_candidate_vsoftmax_1 : 131072 ≤ limits "candidate_vsoftmax_1") (same0 : ∀ off, off < 131072 → s.mem "vmasked_fill_3" off = t.mem "candidate_vmasked_fill_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal71 rows).surfaceBody (widthCandidate71 rows).surfaceBody
      ⟨"vsoftmax_1","candidate_vsoftmax_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal71 rest rows s limits cap_vmasked_fill_3 fit (fit.trans cap_vsoftmax_1)
  have rightSafe := safeCandidate71 rest rows t limits cap_candidate_vmasked_fill_3 fit (fit.trans cap_candidate_vsoftmax_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal71 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate71 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsoftmax_1" i=b.mem "candidate_vsoftmax_1" i
    rw [ha,hb]
    exact values71 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal71 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate71 rest rows t r i outside

theorem pairedStage71 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmasked_fill_3 : 131072 ≤ limits "vmasked_fill_3") (cap_candidate_vmasked_fill_3 : 131072 ≤ limits "candidate_vmasked_fill_3") (cap_vsoftmax_1 : 131072 ≤ limits "vsoftmax_1") (cap_candidate_vsoftmax_1 : 131072 ≤ limits "candidate_vsoftmax_1") (same0 : ∀ off, off < 131072 → s.mem "vmasked_fill_3" off = t.mem "candidate_vmasked_fill_3" off) :
    ∃ a b, StageResult (model rest) limits original71.surfaceBody candidate71.surfaceBody written71 s t a b := by
  simpa only [widthOriginal71_exact,widthCandidate71_exact,written71] using
    pairedAt71 rest limits s t 131072 (Nat.le_refl _) cap_vmasked_fill_3 cap_candidate_vmasked_fill_3 cap_vsoftmax_1 cap_candidate_vsoftmax_1 same0

#axiomsClean pairedAt71

#axiomsClean pairedStage71
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
