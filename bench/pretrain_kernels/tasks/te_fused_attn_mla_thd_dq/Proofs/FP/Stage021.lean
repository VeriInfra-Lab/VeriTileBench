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

def widthOriginal21 (rows : Nat) : ComputeKernel :=
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = tl.load($(vsoftmax_backward_data_ptr) + ((((r21_z / $(16384)) % $(4)) * $(16384)) + (((r21_z / $(128)) % $(128)) * $(128)) + (r21_z % $(128))), dtype=tl.float32)
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(vto_copy_3_ptr) + r21_z, r21_value)
  }

theorem widthOriginal21_exact : widthOriginal21 65536=original21 := rfl

def runOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal21 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vsoftmax_backward_data") (fit : rows≤65536) (out : rows≤b "vto_copy_3") :
    Safety.traceSafeList (model rest) b (widthOriginal21 rows).surfaceBody s := by
  simp [widthOriginal21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_3" ∨ rows ≤ i) :
    (runOriginal21 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal21]
  exact DenseRoundtrip.dense_frame rows "vto_copy_3" _ _ r i outside

#axiomsClean safeOriginal21
#axiomsClean frameOriginal21

def widthCandidate21 (rows : Nat) : ComputeKernel :=
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = tl.load($(candidate_vsoftmax_backward_data_ptr) + ((((r21_z / $(16384)) % $(4)) * $(16384)) + (((r21_z / $(128)) % $(128)) * $(128)) + (r21_z % $(128))), dtype=tl.float32)
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(candidate_vto_copy_3_ptr) + r21_z, r21_value)
  }

theorem widthCandidate21_exact : widthCandidate21 65536=candidate21 := rfl

def runCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate21 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vsoftmax_backward_data") (fit : rows≤65536) (out : rows≤b "candidate_vto_copy_3") :
    Safety.traceSafeList (model rest) b (widthCandidate21 rows).surfaceBody s := by
  simp [widthCandidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_3" ∨ rows ≤ i) :
    (runCandidate21 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate21]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_3" _ _ r i outside

#axiomsClean safeCandidate21
#axiomsClean frameCandidate21

theorem values21 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vsoftmax_backward_data" off=t.mem "candidate_vsoftmax_backward_data" off)
    (j : Fin rows) :
    (runOriginal21 rest rows s).val.mem "vto_copy_3" j.val =
      (runCandidate21 rest rows t).val.mem "candidate_vto_copy_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal21,runCandidate21]
  rw [PointwiseScratch.dense_at rows "vto_copy_3" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values21

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written21 : RegionPair := ⟨"vto_copy_3","candidate_vto_copy_3",65536⟩

attribute [local irreducible] runOriginal21 runCandidate21 in
theorem pairedAt21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vsoftmax_backward_data : 65536 ≤ limits "vsoftmax_backward_data") (cap_candidate_vsoftmax_backward_data : 65536 ≤ limits "candidate_vsoftmax_backward_data") (cap_vto_copy_3 : 65536 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 65536 ≤ limits "candidate_vto_copy_3") (same0 : ∀ off, off < 65536 → s.mem "vsoftmax_backward_data" off = t.mem "candidate_vsoftmax_backward_data" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal21 rows).surfaceBody (widthCandidate21 rows).surfaceBody
      ⟨"vto_copy_3","candidate_vto_copy_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal21 rest rows s limits cap_vsoftmax_backward_data fit (fit.trans cap_vto_copy_3)
  have rightSafe := safeCandidate21 rest rows t limits cap_candidate_vsoftmax_backward_data fit (fit.trans cap_candidate_vto_copy_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal21 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate21 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_3" i=b.mem "candidate_vto_copy_3" i
    rw [ha,hb]
    exact values21 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal21 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate21 rest rows t r i outside

theorem pairedStage21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsoftmax_backward_data : 65536 ≤ limits "vsoftmax_backward_data") (cap_candidate_vsoftmax_backward_data : 65536 ≤ limits "candidate_vsoftmax_backward_data") (cap_vto_copy_3 : 65536 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 65536 ≤ limits "candidate_vto_copy_3") (same0 : ∀ off, off < 65536 → s.mem "vsoftmax_backward_data" off = t.mem "candidate_vsoftmax_backward_data" off) :
    ∃ a b, StageResult (model rest) limits original21.surfaceBody candidate21.surfaceBody written21 s t a b := by
  simpa only [widthOriginal21_exact,widthCandidate21_exact,written21] using
    pairedAt21 rest limits s t 65536 (Nat.le_refl _) cap_vsoftmax_backward_data cap_candidate_vsoftmax_backward_data cap_vto_copy_3 cap_candidate_vto_copy_3 same0

#axiomsClean pairedAt21

#axiomsClean pairedStage21
end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
