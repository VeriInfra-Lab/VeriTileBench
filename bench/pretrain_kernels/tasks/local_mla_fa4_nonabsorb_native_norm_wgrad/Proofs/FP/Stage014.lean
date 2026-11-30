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

def widthOriginal14 (rows : Nat) : ComputeKernel :=
  let vmul_6_ptr : RegionName := "vmul_6"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = tl.load($(vmul_6_ptr) + ((((r14_z / $(1024)) % $(512)) * $(1024)) + (r14_z % $(1024))), dtype=tl.float32)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(vto_copy_6_ptr) + r14_z, r14_value)
  }

theorem widthOriginal14_exact : widthOriginal14 524288=original14 := rfl

def runOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 524288≤b "vmul_6") (fit : rows≤524288) (out : rows≤b "vto_copy_6") :
    Safety.traceSafeList (model rest) b (widthOriginal14 rows).surfaceBody s := by
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_6" ∨ rows ≤ i) :
    (runOriginal14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal14]
  exact DenseRoundtrip.dense_frame rows "vto_copy_6" _ _ r i outside

#axiomsClean safeOriginal14
#axiomsClean frameOriginal14

def widthCandidate14 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = tl.load($(candidate_vmul_6_ptr) + ((((r14_z / $(1024)) % $(512)) * $(1024)) + (r14_z % $(1024))), dtype=tl.float32)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(candidate_vto_copy_6_ptr) + r14_z, r14_value)
  }

theorem widthCandidate14_exact : widthCandidate14 524288=candidate14 := rfl

def runCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 524288≤b "candidate_vmul_6") (fit : rows≤524288) (out : rows≤b "candidate_vto_copy_6") :
    Safety.traceSafeList (model rest) b (widthCandidate14 rows).surfaceBody s := by
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_6" ∨ rows ≤ i) :
    (runCandidate14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate14]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_6" _ _ r i outside

#axiomsClean safeCandidate14
#axiomsClean frameCandidate14

theorem values14 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤524288)
    (same0 : ∀ off, off<524288 → s.mem "vmul_6" off=t.mem "candidate_vmul_6" off)
    (j : Fin rows) :
    (runOriginal14 rest rows s).val.mem "vto_copy_6" j.val =
      (runCandidate14 rest rows t).val.mem "candidate_vto_copy_6" j.val := by
  have inside := j.isLt
  simp only [runOriginal14,runCandidate14]
  rw [PointwiseScratch.dense_at rows "vto_copy_6" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_6" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values14

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written14 : RegionPair := ⟨"vto_copy_6","candidate_vto_copy_6",524288⟩

attribute [local irreducible] runOriginal14 runCandidate14 in
theorem pairedAt14 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 524288) (cap_vmul_6 : 524288 ≤ limits "vmul_6") (cap_candidate_vmul_6 : 524288 ≤ limits "candidate_vmul_6") (cap_vto_copy_6 : 524288 ≤ limits "vto_copy_6") (cap_candidate_vto_copy_6 : 524288 ≤ limits "candidate_vto_copy_6") (same0 : ∀ off, off < 524288 → s.mem "vmul_6" off = t.mem "candidate_vmul_6" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal14 rows).surfaceBody (widthCandidate14 rows).surfaceBody
      ⟨"vto_copy_6","candidate_vto_copy_6",rows⟩ s t a b := by
  have leftSafe := safeOriginal14 rest rows s limits cap_vmul_6 fit (fit.trans cap_vto_copy_6)
  have rightSafe := safeCandidate14 rest rows t limits cap_candidate_vmul_6 fit (fit.trans cap_candidate_vto_copy_6)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal14 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate14 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_6" i=b.mem "candidate_vto_copy_6" i
    rw [ha,hb]
    exact values14 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal14 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate14 rest rows t r i outside

theorem pairedStage14 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_6 : 524288 ≤ limits "vmul_6") (cap_candidate_vmul_6 : 524288 ≤ limits "candidate_vmul_6") (cap_vto_copy_6 : 524288 ≤ limits "vto_copy_6") (cap_candidate_vto_copy_6 : 524288 ≤ limits "candidate_vto_copy_6") (same0 : ∀ off, off < 524288 → s.mem "vmul_6" off = t.mem "candidate_vmul_6" off) :
    ∃ a b, StageResult (model rest) limits original14.surfaceBody candidate14.surfaceBody written14 s t a b := by
  simpa only [widthOriginal14_exact,widthCandidate14_exact,written14] using
    pairedAt14 rest limits s t 524288 (Nat.le_refl _) cap_vmul_6 cap_candidate_vmul_6 cap_vto_copy_6 cap_candidate_vto_copy_6 same0

#axiomsClean pairedAt14

#axiomsClean pairedStage14
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
