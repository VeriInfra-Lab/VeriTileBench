import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dq.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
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
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  triton {
    r20_z = tl.arange($(rows))
    r20_lane = tl.arange($(128))
    r20_row_values = tl.load($(vsoftmax_ptr) + ((((r20_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r20_z[:, None] / $(128)) % $(128)) * $(128)) + (r20_lane[None, :] % $(128))), dtype=tl.float32)
    r20_row_grad = tl.load($(vto_copy_2_ptr) + ((((r20_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r20_z[:, None] / $(128)) % $(128)) * $(128)) + (r20_lane[None, :] % $(128))), dtype=tl.float32)
    r20_weighted = r20_row_grad * r20_row_values
    r20_dot_grad = tl.sum(r20_weighted, axis=1)
    r20_value = (tl.load($(vto_copy_2_ptr) + ((((r20_z / $(16384)) % $(4)) * $(16384)) + (((r20_z / $(128)) % $(128)) * $(128)) + (r20_z % $(128))), dtype=tl.float32) - r20_dot_grad) * tl.load($(vsoftmax_ptr) + ((((r20_z / $(16384)) % $(4)) * $(16384)) + (((r20_z / $(128)) % $(128)) * $(128)) + (r20_z % $(128))), dtype=tl.float32)
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(vsoftmax_backward_data_ptr) + r20_z, r20_value)
  }

theorem widthOriginal20_exact : widthOriginal20 65536=original20 := rfl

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
    (lower0 : 65536≤b "vsoftmax") (lower1 : 65536≤b "vto_copy_2") (fit : rows≤65536) (out : rows≤b "vsoftmax_backward_data") :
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal20 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsoftmax_backward_data" ∨ rows ≤ i) :
    (runOriginal20 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal20]
  exact DenseRoundtrip.dense_frame rows "vsoftmax_backward_data" _ _ r i outside

#axiomsClean safeOriginal20
#axiomsClean frameOriginal20

def widthCandidate20 (rows : Nat) : ComputeKernel :=
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  triton {
    r20_z = tl.arange($(rows))
    r20_lane = tl.arange($(128))
    r20_row_values = tl.load($(candidate_vsoftmax_ptr) + ((((r20_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r20_z[:, None] / $(128)) % $(128)) * $(128)) + (r20_lane[None, :] % $(128))), dtype=tl.float32)
    r20_row_grad = tl.load($(candidate_vto_copy_2_ptr) + ((((r20_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r20_z[:, None] / $(128)) % $(128)) * $(128)) + (r20_lane[None, :] % $(128))), dtype=tl.float32)
    r20_weighted = r20_row_grad * r20_row_values
    r20_dot_grad = tl.sum(r20_weighted, axis=1)
    r20_value = (tl.load($(candidate_vto_copy_2_ptr) + ((((r20_z / $(16384)) % $(4)) * $(16384)) + (((r20_z / $(128)) % $(128)) * $(128)) + (r20_z % $(128))), dtype=tl.float32) - r20_dot_grad) * tl.load($(candidate_vsoftmax_ptr) + ((((r20_z / $(16384)) % $(4)) * $(16384)) + (((r20_z / $(128)) % $(128)) * $(128)) + (r20_z % $(128))), dtype=tl.float32)
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(candidate_vsoftmax_backward_data_ptr) + r20_z, r20_value)
  }

theorem widthCandidate20_exact : widthCandidate20 65536=candidate20 := rfl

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
    (lower0 : 65536≤b "candidate_vsoftmax") (lower1 : 65536≤b "candidate_vto_copy_2") (fit : rows≤65536) (out : rows≤b "candidate_vsoftmax_backward_data") :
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate20 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsoftmax_backward_data" ∨ rows ≤ i) :
    (runCandidate20 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate20]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax_backward_data" _ _ r i outside

#axiomsClean safeCandidate20
#axiomsClean frameCandidate20

theorem values20 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vsoftmax" off=t.mem "candidate_vsoftmax" off) (same1 : ∀ off, off<65536 → s.mem "vto_copy_2" off=t.mem "candidate_vto_copy_2" off)
    (j : Fin rows) :
    (runOriginal20 rest rows s).val.mem "vsoftmax_backward_data" j.val =
      (runCandidate20 rest rows t).val.mem "candidate_vsoftmax_backward_data" j.val := by
  have inside := j.isLt
  simp only [runOriginal20,runCandidate20]
  rw [PointwiseScratch.dense_at rows "vsoftmax_backward_data" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsoftmax_backward_data" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values20

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written20 : RegionPair := ⟨"vsoftmax_backward_data","candidate_vsoftmax_backward_data",65536⟩

attribute [local irreducible] runOriginal20 runCandidate20 in
theorem pairedAt20 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vsoftmax : 65536 ≤ limits "vsoftmax") (cap_vto_copy_2 : 65536 ≤ limits "vto_copy_2") (cap_candidate_vsoftmax : 65536 ≤ limits "candidate_vsoftmax") (cap_candidate_vto_copy_2 : 65536 ≤ limits "candidate_vto_copy_2") (cap_vsoftmax_backward_data : 65536 ≤ limits "vsoftmax_backward_data") (cap_candidate_vsoftmax_backward_data : 65536 ≤ limits "candidate_vsoftmax_backward_data") (same0 : ∀ off, off < 65536 → s.mem "vsoftmax" off = t.mem "candidate_vsoftmax" off) (same1 : ∀ off, off < 65536 → s.mem "vto_copy_2" off = t.mem "candidate_vto_copy_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal20 rows).surfaceBody (widthCandidate20 rows).surfaceBody
      ⟨"vsoftmax_backward_data","candidate_vsoftmax_backward_data",rows⟩ s t a b := by
  have leftSafe := safeOriginal20 rest rows s limits cap_vsoftmax cap_vto_copy_2 fit (fit.trans cap_vsoftmax_backward_data)
  have rightSafe := safeCandidate20 rest rows t limits cap_candidate_vsoftmax cap_candidate_vto_copy_2 fit (fit.trans cap_candidate_vsoftmax_backward_data)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal20 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate20 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsoftmax_backward_data" i=b.mem "candidate_vsoftmax_backward_data" i
    rw [ha,hb]
    exact values20 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal20 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate20 rest rows t r i outside

theorem pairedStage20 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsoftmax : 65536 ≤ limits "vsoftmax") (cap_vto_copy_2 : 65536 ≤ limits "vto_copy_2") (cap_candidate_vsoftmax : 65536 ≤ limits "candidate_vsoftmax") (cap_candidate_vto_copy_2 : 65536 ≤ limits "candidate_vto_copy_2") (cap_vsoftmax_backward_data : 65536 ≤ limits "vsoftmax_backward_data") (cap_candidate_vsoftmax_backward_data : 65536 ≤ limits "candidate_vsoftmax_backward_data") (same0 : ∀ off, off < 65536 → s.mem "vsoftmax" off = t.mem "candidate_vsoftmax" off) (same1 : ∀ off, off < 65536 → s.mem "vto_copy_2" off = t.mem "candidate_vto_copy_2" off) :
    ∃ a b, StageResult (model rest) limits original20.surfaceBody candidate20.surfaceBody written20 s t a b := by
  simpa only [widthOriginal20_exact,widthCandidate20_exact,written20] using
    pairedAt20 rest limits s t 65536 (Nat.le_refl _) cap_vsoftmax cap_vto_copy_2 cap_candidate_vsoftmax cap_candidate_vto_copy_2 cap_vsoftmax_backward_data cap_candidate_vsoftmax_backward_data same0 same1

#axiomsClean pairedAt20

#axiomsClean pairedStage20
end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
