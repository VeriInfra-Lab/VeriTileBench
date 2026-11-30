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

def widthOriginal118 (rows : Nat) : ComputeKernel :=
  let vneg_1_ptr : RegionName := "vneg_1"
  let vmul_29_ptr : RegionName := "vmul_29"
  triton {
    r118_z = tl.arange($(rows))
    r118_value = (tl.load($(vneg_1_ptr) + ((((r118_z / $(32768)) % $(2)) * $(32768)) + (((r118_z / $(4096)) % $(8)) * $(4096)) + (((r118_z / $(32)) % $(128)) * $(32)) + (r118_z % $(32))), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r118_value = r118_value.to(tl.bfloat16)
    r118_value = tl.broadcast_to(r118_value, [$(rows)])
    tl.store($(vmul_29_ptr) + r118_z, r118_value)
  }

theorem widthOriginal118_exact : widthOriginal118 65536=original118 := rfl

def runOriginal118 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal118 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal118,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal118 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vneg_1") (fit : rows≤65536) (out : rows≤b "vmul_29") :
    Safety.traceSafeList (model rest) b (widthOriginal118 rows).surfaceBody s := by
  simp [widthOriginal118,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal118 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_29" ∨ rows ≤ i) :
    (runOriginal118 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal118]
  exact DenseRoundtrip.dense_frame rows "vmul_29" _ _ r i outside

#axiomsClean safeOriginal118
#axiomsClean frameOriginal118

def widthCandidate118 (rows : Nat) : ComputeKernel :=
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  let candidate_vmul_29_ptr : RegionName := "candidate_vmul_29"
  triton {
    r118_z = tl.arange($(rows))
    r118_value = (tl.load($(candidate_vneg_1_ptr) + ((((r118_z / $(32768)) % $(2)) * $(32768)) + (((r118_z / $(4096)) % $(8)) * $(4096)) + (((r118_z / $(32)) % $(128)) * $(32)) + (r118_z % $(32))), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r118_value = r118_value.to(tl.bfloat16)
    r118_value = tl.broadcast_to(r118_value, [$(rows)])
    tl.store($(candidate_vmul_29_ptr) + r118_z, r118_value)
  }

theorem widthCandidate118_exact : widthCandidate118 65536=candidate118 := rfl

def runCandidate118 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate118 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate118,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate118 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vneg_1") (fit : rows≤65536) (out : rows≤b "candidate_vmul_29") :
    Safety.traceSafeList (model rest) b (widthCandidate118 rows).surfaceBody s := by
  simp [widthCandidate118,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate118 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_29" ∨ rows ≤ i) :
    (runCandidate118 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate118]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_29" _ _ r i outside

#axiomsClean safeCandidate118
#axiomsClean frameCandidate118

theorem values118 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vneg_1" off=t.mem "candidate_vneg_1" off)
    (j : Fin rows) :
    (runOriginal118 rest rows s).val.mem "vmul_29" j.val =
      (runCandidate118 rest rows t).val.mem "candidate_vmul_29" j.val := by
  have inside := j.isLt
  simp only [runOriginal118,runCandidate118]
  rw [PointwiseScratch.dense_at rows "vmul_29" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_29" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values118

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written118 : RegionPair := ⟨"vmul_29","candidate_vmul_29",65536⟩

attribute [local irreducible] runOriginal118 runCandidate118 in
theorem pairedAt118 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vneg_1 : 65536 ≤ limits "vneg_1") (cap_candidate_vneg_1 : 65536 ≤ limits "candidate_vneg_1") (cap_vmul_29 : 65536 ≤ limits "vmul_29") (cap_candidate_vmul_29 : 65536 ≤ limits "candidate_vmul_29") (same0 : ∀ off, off < 65536 → s.mem "vneg_1" off = t.mem "candidate_vneg_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal118 rows).surfaceBody (widthCandidate118 rows).surfaceBody
      ⟨"vmul_29","candidate_vmul_29",rows⟩ s t a b := by
  have leftSafe := safeOriginal118 rest rows s limits cap_vneg_1 fit (fit.trans cap_vmul_29)
  have rightSafe := safeCandidate118 rest rows t limits cap_candidate_vneg_1 fit (fit.trans cap_candidate_vmul_29)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal118 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate118 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_29" i=b.mem "candidate_vmul_29" i
    rw [ha,hb]
    exact values118 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal118 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate118 rest rows t r i outside

theorem pairedStage118 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vneg_1 : 65536 ≤ limits "vneg_1") (cap_candidate_vneg_1 : 65536 ≤ limits "candidate_vneg_1") (cap_vmul_29 : 65536 ≤ limits "vmul_29") (cap_candidate_vmul_29 : 65536 ≤ limits "candidate_vmul_29") (same0 : ∀ off, off < 65536 → s.mem "vneg_1" off = t.mem "candidate_vneg_1" off) :
    ∃ a b, StageResult (model rest) limits original118.surfaceBody candidate118.surfaceBody written118 s t a b := by
  simpa only [widthOriginal118_exact,widthCandidate118_exact,written118] using
    pairedAt118 rest limits s t 65536 (Nat.le_refl _) cap_vneg_1 cap_candidate_vneg_1 cap_vmul_29 cap_candidate_vmul_29 same0

#axiomsClean pairedAt118

#axiomsClean pairedStage118
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
