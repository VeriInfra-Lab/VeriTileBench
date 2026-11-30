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

def widthOriginal17 (rows : Nat) : ComputeKernel :=
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vsoftmax_2_ptr : RegionName := "vsoftmax_2"
  triton {
    r17_z = tl.arange($(rows))
    r17_lane = tl.arange($(128))
    r17_row_values = tl.load($(vto_copy_4_ptr) + ((((r17_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r17_z[:, None] / $(128)) % $(128)) * $(128)) + (r17_lane[None, :] % $(128))), dtype=tl.float32)
    r17_maximum = tl.max(r17_row_values, axis=1, keep_dims=true)
    r17_weights = tl.exp(r17_row_values - r17_maximum)
    r17_total = tl.sum(r17_weights, axis=1)
    r17_maximum = tl.max(r17_row_values, axis=1)
    r17_value = tl.exp(tl.load($(vto_copy_4_ptr) + ((((r17_z / $(16384)) % $(4)) * $(16384)) + (((r17_z / $(128)) % $(128)) * $(128)) + (r17_z % $(128))), dtype=tl.float32) - r17_maximum) / r17_total
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(vsoftmax_2_ptr) + r17_z, r17_value)
  }

theorem widthOriginal17_exact : widthOriginal17 65536=original17 := rfl

def runOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vto_copy_4") (fit : rows≤65536) (out : rows≤b "vsoftmax_2") :
    Safety.traceSafeList (model rest) b (widthOriginal17 rows).surfaceBody s := by
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsoftmax_2" ∨ rows ≤ i) :
    (runOriginal17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal17]
  exact DenseRoundtrip.dense_frame rows "vsoftmax_2" _ _ r i outside

#axiomsClean safeOriginal17
#axiomsClean frameOriginal17

def widthCandidate17 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  let candidate_vsoftmax_2_ptr : RegionName := "candidate_vsoftmax_2"
  triton {
    r17_z = tl.arange($(rows))
    r17_lane = tl.arange($(128))
    r17_row_values = tl.load($(candidate_vto_copy_4_ptr) + ((((r17_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r17_z[:, None] / $(128)) % $(128)) * $(128)) + (r17_lane[None, :] % $(128))), dtype=tl.float32)
    r17_maximum = tl.max(r17_row_values, axis=1, keep_dims=true)
    r17_weights = tl.exp(r17_row_values - r17_maximum)
    r17_total = tl.sum(r17_weights, axis=1)
    r17_maximum = tl.max(r17_row_values, axis=1)
    r17_value = tl.exp(tl.load($(candidate_vto_copy_4_ptr) + ((((r17_z / $(16384)) % $(4)) * $(16384)) + (((r17_z / $(128)) % $(128)) * $(128)) + (r17_z % $(128))), dtype=tl.float32) - r17_maximum) / r17_total
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(candidate_vsoftmax_2_ptr) + r17_z, r17_value)
  }

theorem widthCandidate17_exact : widthCandidate17 65536=candidate17 := rfl

def runCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vto_copy_4") (fit : rows≤65536) (out : rows≤b "candidate_vsoftmax_2") :
    Safety.traceSafeList (model rest) b (widthCandidate17 rows).surfaceBody s := by
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsoftmax_2" ∨ rows ≤ i) :
    (runCandidate17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate17]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax_2" _ _ r i outside

#axiomsClean safeCandidate17
#axiomsClean frameCandidate17

theorem values17 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_4" off=t.mem "candidate_vto_copy_4" off)
    (j : Fin rows) :
    (runOriginal17 rest rows s).val.mem "vsoftmax_2" j.val =
      (runCandidate17 rest rows t).val.mem "candidate_vsoftmax_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal17,runCandidate17]
  rw [PointwiseScratch.dense_at rows "vsoftmax_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsoftmax_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values17

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written17 : RegionPair := ⟨"vsoftmax_2","candidate_vsoftmax_2",65536⟩

attribute [local irreducible] runOriginal17 runCandidate17 in
theorem pairedAt17 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_4 : 65536 ≤ limits "vto_copy_4") (cap_candidate_vto_copy_4 : 65536 ≤ limits "candidate_vto_copy_4") (cap_vsoftmax_2 : 65536 ≤ limits "vsoftmax_2") (cap_candidate_vsoftmax_2 : 65536 ≤ limits "candidate_vsoftmax_2") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_4" off = t.mem "candidate_vto_copy_4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal17 rows).surfaceBody (widthCandidate17 rows).surfaceBody
      ⟨"vsoftmax_2","candidate_vsoftmax_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal17 rest rows s limits cap_vto_copy_4 fit (fit.trans cap_vsoftmax_2)
  have rightSafe := safeCandidate17 rest rows t limits cap_candidate_vto_copy_4 fit (fit.trans cap_candidate_vsoftmax_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal17 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate17 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsoftmax_2" i=b.mem "candidate_vsoftmax_2" i
    rw [ha,hb]
    exact values17 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal17 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate17 rest rows t r i outside

theorem pairedStage17 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_4 : 65536 ≤ limits "vto_copy_4") (cap_candidate_vto_copy_4 : 65536 ≤ limits "candidate_vto_copy_4") (cap_vsoftmax_2 : 65536 ≤ limits "vsoftmax_2") (cap_candidate_vsoftmax_2 : 65536 ≤ limits "candidate_vsoftmax_2") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_4" off = t.mem "candidate_vto_copy_4" off) :
    ∃ a b, StageResult (model rest) limits original17.surfaceBody candidate17.surfaceBody written17 s t a b := by
  simpa only [widthOriginal17_exact,widthCandidate17_exact,written17] using
    pairedAt17 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_4 cap_candidate_vto_copy_4 cap_vsoftmax_2 cap_candidate_vsoftmax_2 same0

#axiomsClean pairedAt17

#axiomsClean pairedStage17
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
