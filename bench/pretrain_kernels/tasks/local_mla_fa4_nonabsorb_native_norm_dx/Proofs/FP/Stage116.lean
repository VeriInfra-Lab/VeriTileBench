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

def widthOriginal116 (rows : Nat) : ComputeKernel :=
  let vadd_10_ptr : RegionName := "vadd_10"
  let vmul_28_ptr : RegionName := "vmul_28"
  triton {
    r116_z = tl.arange($(rows))
    r116_value = (tl.load($(vadd_10_ptr) + ((((r116_z / $(32768)) % $(2)) * $(196608)) + (((r116_z / $(32)) % $(128)) * $(1536)) + (((r116_z / $(4096)) % $(8)) * $(192)) + (r116_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r116_value = r116_value.to(tl.bfloat16)
    r116_value = tl.broadcast_to(r116_value, [$(rows)])
    tl.store($(vmul_28_ptr) + r116_z, r116_value)
  }

theorem widthOriginal116_exact : widthOriginal116 65536=original116 := rfl

def runOriginal116 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal116 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal116,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal116 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vadd_10") (fit : rows≤65536) (out : rows≤b "vmul_28") :
    Safety.traceSafeList (model rest) b (widthOriginal116 rows).surfaceBody s := by
  simp [widthOriginal116,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal116 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_28" ∨ rows ≤ i) :
    (runOriginal116 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal116]
  exact DenseRoundtrip.dense_frame rows "vmul_28" _ _ r i outside

#axiomsClean safeOriginal116
#axiomsClean frameOriginal116

def widthCandidate116 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vmul_28_ptr : RegionName := "candidate_vmul_28"
  triton {
    r116_z = tl.arange($(rows))
    r116_value = (tl.load($(candidate_vadd_10_ptr) + ((((r116_z / $(32768)) % $(2)) * $(196608)) + (((r116_z / $(32)) % $(128)) * $(1536)) + (((r116_z / $(4096)) % $(8)) * $(192)) + (r116_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r116_value = r116_value.to(tl.bfloat16)
    r116_value = tl.broadcast_to(r116_value, [$(rows)])
    tl.store($(candidate_vmul_28_ptr) + r116_z, r116_value)
  }

theorem widthCandidate116_exact : widthCandidate116 65536=candidate116 := rfl

def runCandidate116 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate116 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate116,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate116 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vadd_10") (fit : rows≤65536) (out : rows≤b "candidate_vmul_28") :
    Safety.traceSafeList (model rest) b (widthCandidate116 rows).surfaceBody s := by
  simp [widthCandidate116,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate116 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_28" ∨ rows ≤ i) :
    (runCandidate116 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate116]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_28" _ _ r i outside

#axiomsClean safeCandidate116
#axiomsClean frameCandidate116

theorem values116 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<393216 → s.mem "vadd_10" off=t.mem "candidate_vadd_10" off)
    (j : Fin rows) :
    (runOriginal116 rest rows s).val.mem "vmul_28" j.val =
      (runCandidate116 rest rows t).val.mem "candidate_vmul_28" j.val := by
  have inside := j.isLt
  simp only [runOriginal116,runCandidate116]
  rw [PointwiseScratch.dense_at rows "vmul_28" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_28" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values116

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written116 : RegionPair := ⟨"vmul_28","candidate_vmul_28",65536⟩

attribute [local irreducible] runOriginal116 runCandidate116 in
theorem pairedAt116 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (cap_vmul_28 : 65536 ≤ limits "vmul_28") (cap_candidate_vmul_28 : 65536 ≤ limits "candidate_vmul_28") (same0 : ∀ off, off < 393216 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal116 rows).surfaceBody (widthCandidate116 rows).surfaceBody
      ⟨"vmul_28","candidate_vmul_28",rows⟩ s t a b := by
  have leftSafe := safeOriginal116 rest rows s limits cap_vadd_10 fit (fit.trans cap_vmul_28)
  have rightSafe := safeCandidate116 rest rows t limits cap_candidate_vadd_10 fit (fit.trans cap_candidate_vmul_28)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal116 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate116 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_28" i=b.mem "candidate_vmul_28" i
    rw [ha,hb]
    exact values116 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal116 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate116 rest rows t r i outside

theorem pairedStage116 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (cap_vmul_28 : 65536 ≤ limits "vmul_28") (cap_candidate_vmul_28 : 65536 ≤ limits "candidate_vmul_28") (same0 : ∀ off, off < 393216 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) :
    ∃ a b, StageResult (model rest) limits original116.surfaceBody candidate116.surfaceBody written116 s t a b := by
  simpa only [widthOriginal116_exact,widthCandidate116_exact,written116] using
    pairedAt116 rest limits s t 65536 (Nat.le_refl _) cap_vadd_10 cap_candidate_vadd_10 cap_vmul_28 cap_candidate_vmul_28 same0

#axiomsClean pairedAt116

#axiomsClean pairedStage116
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
