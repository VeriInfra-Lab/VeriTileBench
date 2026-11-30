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

def widthOriginal120 (rows : Nat) : ComputeKernel :=
  let vadd_10_ptr : RegionName := "vadd_10"
  let vmul_30_ptr : RegionName := "vmul_30"
  triton {
    r120_z = tl.arange($(rows))
    r120_value = (tl.load($(vadd_10_ptr) + ((((r120_z / $(32768)) % $(2)) * $(196608)) + (((r120_z / $(32)) % $(128)) * $(1536)) + (((r120_z / $(4096)) % $(8)) * $(192)) + (r120_z % $(32)) + $(128)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r120_value = r120_value.to(tl.bfloat16)
    r120_value = tl.broadcast_to(r120_value, [$(rows)])
    tl.store($(vmul_30_ptr) + r120_z, r120_value)
  }

theorem widthOriginal120_exact : widthOriginal120 65536=original120 := rfl

def runOriginal120 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal120 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal120,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal120 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vadd_10") (fit : rows≤65536) (out : rows≤b "vmul_30") :
    Safety.traceSafeList (model rest) b (widthOriginal120 rows).surfaceBody s := by
  simp [widthOriginal120,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal120 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_30" ∨ rows ≤ i) :
    (runOriginal120 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal120]
  exact DenseRoundtrip.dense_frame rows "vmul_30" _ _ r i outside

#axiomsClean safeOriginal120
#axiomsClean frameOriginal120

def widthCandidate120 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vmul_30_ptr : RegionName := "candidate_vmul_30"
  triton {
    r120_z = tl.arange($(rows))
    r120_value = (tl.load($(candidate_vadd_10_ptr) + ((((r120_z / $(32768)) % $(2)) * $(196608)) + (((r120_z / $(32)) % $(128)) * $(1536)) + (((r120_z / $(4096)) % $(8)) * $(192)) + (r120_z % $(32)) + $(128)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r120_value = r120_value.to(tl.bfloat16)
    r120_value = tl.broadcast_to(r120_value, [$(rows)])
    tl.store($(candidate_vmul_30_ptr) + r120_z, r120_value)
  }

theorem widthCandidate120_exact : widthCandidate120 65536=candidate120 := rfl

def runCandidate120 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate120 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate120,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate120 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vadd_10") (fit : rows≤65536) (out : rows≤b "candidate_vmul_30") :
    Safety.traceSafeList (model rest) b (widthCandidate120 rows).surfaceBody s := by
  simp [widthCandidate120,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate120 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_30" ∨ rows ≤ i) :
    (runCandidate120 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate120]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_30" _ _ r i outside

#axiomsClean safeCandidate120
#axiomsClean frameCandidate120

theorem values120 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<393216 → s.mem "vadd_10" off=t.mem "candidate_vadd_10" off)
    (j : Fin rows) :
    (runOriginal120 rest rows s).val.mem "vmul_30" j.val =
      (runCandidate120 rest rows t).val.mem "candidate_vmul_30" j.val := by
  have inside := j.isLt
  simp only [runOriginal120,runCandidate120]
  rw [PointwiseScratch.dense_at rows "vmul_30" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_30" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values120

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written120 : RegionPair := ⟨"vmul_30","candidate_vmul_30",65536⟩

attribute [local irreducible] runOriginal120 runCandidate120 in
theorem pairedAt120 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (cap_vmul_30 : 65536 ≤ limits "vmul_30") (cap_candidate_vmul_30 : 65536 ≤ limits "candidate_vmul_30") (same0 : ∀ off, off < 393216 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal120 rows).surfaceBody (widthCandidate120 rows).surfaceBody
      ⟨"vmul_30","candidate_vmul_30",rows⟩ s t a b := by
  have leftSafe := safeOriginal120 rest rows s limits cap_vadd_10 fit (fit.trans cap_vmul_30)
  have rightSafe := safeCandidate120 rest rows t limits cap_candidate_vadd_10 fit (fit.trans cap_candidate_vmul_30)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal120 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate120 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_30" i=b.mem "candidate_vmul_30" i
    rw [ha,hb]
    exact values120 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal120 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate120 rest rows t r i outside

theorem pairedStage120 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (cap_vmul_30 : 65536 ≤ limits "vmul_30") (cap_candidate_vmul_30 : 65536 ≤ limits "candidate_vmul_30") (same0 : ∀ off, off < 393216 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) :
    ∃ a b, StageResult (model rest) limits original120.surfaceBody candidate120.surfaceBody written120 s t a b := by
  simpa only [widthOriginal120_exact,widthCandidate120_exact,written120] using
    pairedAt120 rest limits s t 65536 (Nat.le_refl _) cap_vadd_10 cap_candidate_vadd_10 cap_vmul_30 cap_candidate_vmul_30 same0

#axiomsClean pairedAt120

#axiomsClean pairedStage120
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
