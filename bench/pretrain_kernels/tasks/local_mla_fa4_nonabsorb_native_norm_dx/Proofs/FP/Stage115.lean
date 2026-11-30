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

def widthOriginal115 (rows : Nat) : ComputeKernel :=
  let vadd_10_ptr : RegionName := "vadd_10"
  let vmul_27_ptr : RegionName := "vmul_27"
  triton {
    r115_z = tl.arange($(rows))
    r115_value = (tl.load($(vadd_10_ptr) + ((((r115_z / $(32768)) % $(2)) * $(196608)) + (((r115_z / $(32)) % $(128)) * $(1536)) + (((r115_z / $(4096)) % $(8)) * $(192)) + (r115_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r115_value = r115_value.to(tl.bfloat16)
    r115_value = tl.broadcast_to(r115_value, [$(rows)])
    tl.store($(vmul_27_ptr) + r115_z, r115_value)
  }

theorem widthOriginal115_exact : widthOriginal115 65536=original115 := rfl

def runOriginal115 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal115 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal115,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal115 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vadd_10") (fit : rows≤65536) (out : rows≤b "vmul_27") :
    Safety.traceSafeList (model rest) b (widthOriginal115 rows).surfaceBody s := by
  simp [widthOriginal115,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal115 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_27" ∨ rows ≤ i) :
    (runOriginal115 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal115]
  exact DenseRoundtrip.dense_frame rows "vmul_27" _ _ r i outside

#axiomsClean safeOriginal115
#axiomsClean frameOriginal115

def widthCandidate115 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vmul_27_ptr : RegionName := "candidate_vmul_27"
  triton {
    r115_z = tl.arange($(rows))
    r115_value = (tl.load($(candidate_vadd_10_ptr) + ((((r115_z / $(32768)) % $(2)) * $(196608)) + (((r115_z / $(32)) % $(128)) * $(1536)) + (((r115_z / $(4096)) % $(8)) * $(192)) + (r115_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r115_value = r115_value.to(tl.bfloat16)
    r115_value = tl.broadcast_to(r115_value, [$(rows)])
    tl.store($(candidate_vmul_27_ptr) + r115_z, r115_value)
  }

theorem widthCandidate115_exact : widthCandidate115 65536=candidate115 := rfl

def runCandidate115 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate115 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate115,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate115 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vadd_10") (fit : rows≤65536) (out : rows≤b "candidate_vmul_27") :
    Safety.traceSafeList (model rest) b (widthCandidate115 rows).surfaceBody s := by
  simp [widthCandidate115,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate115 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_27" ∨ rows ≤ i) :
    (runCandidate115 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate115]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_27" _ _ r i outside

#axiomsClean safeCandidate115
#axiomsClean frameCandidate115

theorem values115 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<393216 → s.mem "vadd_10" off=t.mem "candidate_vadd_10" off)
    (j : Fin rows) :
    (runOriginal115 rest rows s).val.mem "vmul_27" j.val =
      (runCandidate115 rest rows t).val.mem "candidate_vmul_27" j.val := by
  have inside := j.isLt
  simp only [runOriginal115,runCandidate115]
  rw [PointwiseScratch.dense_at rows "vmul_27" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_27" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values115

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written115 : RegionPair := ⟨"vmul_27","candidate_vmul_27",65536⟩

attribute [local irreducible] runOriginal115 runCandidate115 in
theorem pairedAt115 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (cap_vmul_27 : 65536 ≤ limits "vmul_27") (cap_candidate_vmul_27 : 65536 ≤ limits "candidate_vmul_27") (same0 : ∀ off, off < 393216 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal115 rows).surfaceBody (widthCandidate115 rows).surfaceBody
      ⟨"vmul_27","candidate_vmul_27",rows⟩ s t a b := by
  have leftSafe := safeOriginal115 rest rows s limits cap_vadd_10 fit (fit.trans cap_vmul_27)
  have rightSafe := safeCandidate115 rest rows t limits cap_candidate_vadd_10 fit (fit.trans cap_candidate_vmul_27)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal115 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate115 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_27" i=b.mem "candidate_vmul_27" i
    rw [ha,hb]
    exact values115 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal115 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate115 rest rows t r i outside

theorem pairedStage115 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (cap_vmul_27 : 65536 ≤ limits "vmul_27") (cap_candidate_vmul_27 : 65536 ≤ limits "candidate_vmul_27") (same0 : ∀ off, off < 393216 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) :
    ∃ a b, StageResult (model rest) limits original115.surfaceBody candidate115.surfaceBody written115 s t a b := by
  simpa only [widthOriginal115_exact,widthCandidate115_exact,written115] using
    pairedAt115 rest limits s t 65536 (Nat.le_refl _) cap_vadd_10 cap_candidate_vadd_10 cap_vmul_27 cap_candidate_vmul_27 same0

#axiomsClean pairedAt115

#axiomsClean pairedStage115
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
