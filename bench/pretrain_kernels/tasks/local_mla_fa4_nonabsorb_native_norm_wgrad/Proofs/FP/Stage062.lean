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

def widthOriginal62 (rows : Nat) : ComputeKernel :=
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vto_copy_23_ptr : RegionName := "vto_copy_23"
  triton {
    r62_z = tl.arange($(rows))
    r62_value = tl.load($(vsoftmax_ptr) + ((((r62_z / $(16384)) % $(8)) * $(16384)) + (((r62_z / $(128)) % $(128)) * $(128)) + (r62_z % $(128))), dtype=tl.float32)
    r62_value = r62_value.to(tl.bfloat16)
    r62_value = tl.broadcast_to(r62_value, [$(rows)])
    tl.store($(vto_copy_23_ptr) + r62_z, r62_value)
  }

theorem widthOriginal62_exact : widthOriginal62 131072=original62 := rfl

def runOriginal62 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal62 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal62,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal62 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vsoftmax") (fit : rows≤131072) (out : rows≤b "vto_copy_23") :
    Safety.traceSafeList (model rest) b (widthOriginal62 rows).surfaceBody s := by
  simp [widthOriginal62,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal62 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_23" ∨ rows ≤ i) :
    (runOriginal62 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal62]
  exact DenseRoundtrip.dense_frame rows "vto_copy_23" _ _ r i outside

#axiomsClean safeOriginal62
#axiomsClean frameOriginal62

def widthCandidate62 (rows : Nat) : ComputeKernel :=
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  triton {
    r62_z = tl.arange($(rows))
    r62_value = tl.load($(candidate_vsoftmax_ptr) + ((((r62_z / $(16384)) % $(8)) * $(16384)) + (((r62_z / $(128)) % $(128)) * $(128)) + (r62_z % $(128))), dtype=tl.float32)
    r62_value = r62_value.to(tl.bfloat16)
    r62_value = tl.broadcast_to(r62_value, [$(rows)])
    tl.store($(candidate_vto_copy_23_ptr) + r62_z, r62_value)
  }

theorem widthCandidate62_exact : widthCandidate62 131072=candidate62 := rfl

def runCandidate62 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate62 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate62,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate62 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vsoftmax") (fit : rows≤131072) (out : rows≤b "candidate_vto_copy_23") :
    Safety.traceSafeList (model rest) b (widthCandidate62 rows).surfaceBody s := by
  simp [widthCandidate62,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate62 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_23" ∨ rows ≤ i) :
    (runCandidate62 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate62]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_23" _ _ r i outside

#axiomsClean safeCandidate62
#axiomsClean frameCandidate62

theorem values62 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vsoftmax" off=t.mem "candidate_vsoftmax" off)
    (j : Fin rows) :
    (runOriginal62 rest rows s).val.mem "vto_copy_23" j.val =
      (runCandidate62 rest rows t).val.mem "candidate_vto_copy_23" j.val := by
  have inside := j.isLt
  simp only [runOriginal62,runCandidate62]
  rw [PointwiseScratch.dense_at rows "vto_copy_23" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_23" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values62

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written62 : RegionPair := ⟨"vto_copy_23","candidate_vto_copy_23",131072⟩

attribute [local irreducible] runOriginal62 runCandidate62 in
theorem pairedAt62 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vsoftmax : 131072 ≤ limits "vsoftmax") (cap_candidate_vsoftmax : 131072 ≤ limits "candidate_vsoftmax") (cap_vto_copy_23 : 131072 ≤ limits "vto_copy_23") (cap_candidate_vto_copy_23 : 131072 ≤ limits "candidate_vto_copy_23") (same0 : ∀ off, off < 131072 → s.mem "vsoftmax" off = t.mem "candidate_vsoftmax" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal62 rows).surfaceBody (widthCandidate62 rows).surfaceBody
      ⟨"vto_copy_23","candidate_vto_copy_23",rows⟩ s t a b := by
  have leftSafe := safeOriginal62 rest rows s limits cap_vsoftmax fit (fit.trans cap_vto_copy_23)
  have rightSafe := safeCandidate62 rest rows t limits cap_candidate_vsoftmax fit (fit.trans cap_candidate_vto_copy_23)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal62 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate62 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_23" i=b.mem "candidate_vto_copy_23" i
    rw [ha,hb]
    exact values62 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal62 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate62 rest rows t r i outside

theorem pairedStage62 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsoftmax : 131072 ≤ limits "vsoftmax") (cap_candidate_vsoftmax : 131072 ≤ limits "candidate_vsoftmax") (cap_vto_copy_23 : 131072 ≤ limits "vto_copy_23") (cap_candidate_vto_copy_23 : 131072 ≤ limits "candidate_vto_copy_23") (same0 : ∀ off, off < 131072 → s.mem "vsoftmax" off = t.mem "candidate_vsoftmax" off) :
    ∃ a b, StageResult (model rest) limits original62.surfaceBody candidate62.surfaceBody written62 s t a b := by
  simpa only [widthOriginal62_exact,widthCandidate62_exact,written62] using
    pairedAt62 rest limits s t 131072 (Nat.le_refl _) cap_vsoftmax cap_candidate_vsoftmax cap_vto_copy_23 cap_candidate_vto_copy_23 same0

#axiomsClean pairedAt62

#axiomsClean pairedStage62
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
