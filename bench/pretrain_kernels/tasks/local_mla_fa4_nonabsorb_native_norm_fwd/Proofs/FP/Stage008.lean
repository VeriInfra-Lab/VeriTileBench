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

def widthOriginal8 (rows : Nat) : ComputeKernel :=
  let parameter6_ptr : RegionName := "parameter6"
  let vmul_6_ptr : RegionName := "vmul_6"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = (tl.load($(parameter6_ptr) + ((((r8_z / $(1024)) % $(512)) * $(1024)) + (r8_z % $(1024))), dtype=tl.float32) * 0.03125)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(vmul_6_ptr) + r8_z, r8_value)
  }

theorem widthOriginal8_exact : widthOriginal8 524288=original8 := rfl

def runOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal8 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 524288≤b "parameter6") (fit : rows≤524288) (out : rows≤b "vmul_6") :
    Safety.traceSafeList (model rest) b (widthOriginal8 rows).surfaceBody s := by
  simp [widthOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_6" ∨ rows ≤ i) :
    (runOriginal8 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal8]
  exact DenseRoundtrip.dense_frame rows "vmul_6" _ _ r i outside

#axiomsClean safeOriginal8
#axiomsClean frameOriginal8

def widthCandidate8 (rows : Nat) : ComputeKernel :=
  let parameter6_ptr : RegionName := "parameter6"
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  triton {
    r8_z = tl.arange($(rows))
    r8_value = (tl.load($(parameter6_ptr) + ((((r8_z / $(1024)) % $(512)) * $(1024)) + (r8_z % $(1024))), dtype=tl.float32) * 0.03125)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(rows)])
    tl.store($(candidate_vmul_6_ptr) + r8_z, r8_value)
  }

theorem widthCandidate8_exact : widthCandidate8 524288=candidate8 := rfl

def runCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate8 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 524288≤b "parameter6") (fit : rows≤524288) (out : rows≤b "candidate_vmul_6") :
    Safety.traceSafeList (model rest) b (widthCandidate8 rows).surfaceBody s := by
  simp [widthCandidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_6" ∨ rows ≤ i) :
    (runCandidate8 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate8]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_6" _ _ r i outside

#axiomsClean safeCandidate8
#axiomsClean frameCandidate8

theorem values8 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤524288)
    (same0 : ∀ off, off<524288 → s.mem "parameter6" off=t.mem "parameter6" off)
    (j : Fin rows) :
    (runOriginal8 rest rows s).val.mem "vmul_6" j.val =
      (runCandidate8 rest rows t).val.mem "candidate_vmul_6" j.val := by
  have inside := j.isLt
  simp only [runOriginal8,runCandidate8]
  rw [PointwiseScratch.dense_at rows "vmul_6" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_6" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values8

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written8 : RegionPair := ⟨"vmul_6","candidate_vmul_6",524288⟩

attribute [local irreducible] runOriginal8 runCandidate8 in
theorem pairedAt8 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 524288) (cap_parameter6 : 524288 ≤ limits "parameter6") (cap_vmul_6 : 524288 ≤ limits "vmul_6") (cap_candidate_vmul_6 : 524288 ≤ limits "candidate_vmul_6") (same0 : ∀ off, off < 524288 → s.mem "parameter6" off = t.mem "parameter6" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal8 rows).surfaceBody (widthCandidate8 rows).surfaceBody
      ⟨"vmul_6","candidate_vmul_6",rows⟩ s t a b := by
  have leftSafe := safeOriginal8 rest rows s limits cap_parameter6 fit (fit.trans cap_vmul_6)
  have rightSafe := safeCandidate8 rest rows t limits cap_parameter6 fit (fit.trans cap_candidate_vmul_6)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal8 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate8 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_6" i=b.mem "candidate_vmul_6" i
    rw [ha,hb]
    exact values8 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal8 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate8 rest rows t r i outside

theorem pairedStage8 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter6 : 524288 ≤ limits "parameter6") (cap_vmul_6 : 524288 ≤ limits "vmul_6") (cap_candidate_vmul_6 : 524288 ≤ limits "candidate_vmul_6") (same0 : ∀ off, off < 524288 → s.mem "parameter6" off = t.mem "parameter6" off) :
    ∃ a b, StageResult (model rest) limits original8.surfaceBody candidate8.surfaceBody written8 s t a b := by
  simpa only [widthOriginal8_exact,widthCandidate8_exact,written8] using
    pairedAt8 rest limits s t 524288 (Nat.le_refl _) cap_parameter6 cap_vmul_6 cap_candidate_vmul_6 same0

#axiomsClean pairedAt8

#axiomsClean pairedStage8
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
