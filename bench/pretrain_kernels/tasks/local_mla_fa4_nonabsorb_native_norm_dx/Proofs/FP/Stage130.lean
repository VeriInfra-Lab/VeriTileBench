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

def widthOriginal130 (rows : Nat) : ComputeKernel :=
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vto_copy_32_ptr : RegionName := "vto_copy_32"
  let vmul_31_ptr : RegionName := "vmul_31"
  triton {
    r130_z = tl.arange($(rows))
    r130_value = (tl.load($(vto_copy_32_ptr) + ((((r130_z / $(32768)) % $(2)) * $(32768)) + (((r130_z / $(256)) % $(128)) * $(256)) + (r130_z % $(256))), dtype=tl.float32) * tl.cast(tl.load($(vto_copy_4_ptr) + (r130_z % $(256)), dtype=tl.bfloat16), tl.float32))
    r130_value = r130_value.to(tl.float32)
    r130_value = tl.broadcast_to(r130_value, [$(rows)])
    tl.store($(vmul_31_ptr) + r130_z, r130_value)
  }

theorem widthOriginal130_exact : widthOriginal130 65536=original130 := rfl

def runOriginal130 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal130 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal130,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal130 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vto_copy_32") (lower1 : 256≤b "vto_copy_4") (fit : rows≤65536) (out : rows≤b "vmul_31") :
    Safety.traceSafeList (model rest) b (widthOriginal130 rows).surfaceBody s := by
  simp [widthOriginal130,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal130 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_31" ∨ rows ≤ i) :
    (runOriginal130 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal130]
  exact DenseRoundtrip.dense_frame rows "vmul_31" _ _ r i outside

#axiomsClean safeOriginal130
#axiomsClean frameOriginal130

def widthCandidate130 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  let candidate_vmul_31_ptr : RegionName := "candidate_vmul_31"
  triton {
    r130_z = tl.arange($(rows))
    r130_value = (tl.load($(candidate_vto_copy_32_ptr) + ((((r130_z / $(32768)) % $(2)) * $(32768)) + (((r130_z / $(256)) % $(128)) * $(256)) + (r130_z % $(256))), dtype=tl.float32) * tl.cast(tl.load($(candidate_vto_copy_4_ptr) + (r130_z % $(256)), dtype=tl.bfloat16), tl.float32))
    r130_value = r130_value.to(tl.float32)
    r130_value = tl.broadcast_to(r130_value, [$(rows)])
    tl.store($(candidate_vmul_31_ptr) + r130_z, r130_value)
  }

theorem widthCandidate130_exact : widthCandidate130 65536=candidate130 := rfl

def runCandidate130 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate130 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate130,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate130 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vto_copy_32") (lower1 : 256≤b "candidate_vto_copy_4") (fit : rows≤65536) (out : rows≤b "candidate_vmul_31") :
    Safety.traceSafeList (model rest) b (widthCandidate130 rows).surfaceBody s := by
  simp [widthCandidate130,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate130 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_31" ∨ rows ≤ i) :
    (runCandidate130 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate130]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_31" _ _ r i outside

#axiomsClean safeCandidate130
#axiomsClean frameCandidate130

theorem values130 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_32" off=t.mem "candidate_vto_copy_32" off) (same1 : ∀ off, off<256 → s.mem "vto_copy_4" off=t.mem "candidate_vto_copy_4" off)
    (j : Fin rows) :
    (runOriginal130 rest rows s).val.mem "vmul_31" j.val =
      (runCandidate130 rest rows t).val.mem "candidate_vmul_31" j.val := by
  have inside := j.isLt
  simp only [runOriginal130,runCandidate130]
  rw [PointwiseScratch.dense_at rows "vmul_31" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_31" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values130

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written130 : RegionPair := ⟨"vmul_31","candidate_vmul_31",65536⟩

attribute [local irreducible] runOriginal130 runCandidate130 in
theorem pairedAt130 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_32 : 65536 ≤ limits "vto_copy_32") (cap_vto_copy_4 : 256 ≤ limits "vto_copy_4") (cap_candidate_vto_copy_32 : 65536 ≤ limits "candidate_vto_copy_32") (cap_candidate_vto_copy_4 : 256 ≤ limits "candidate_vto_copy_4") (cap_vmul_31 : 65536 ≤ limits "vmul_31") (cap_candidate_vmul_31 : 65536 ≤ limits "candidate_vmul_31") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_32" off = t.mem "candidate_vto_copy_32" off) (same1 : ∀ off, off < 256 → s.mem "vto_copy_4" off = t.mem "candidate_vto_copy_4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal130 rows).surfaceBody (widthCandidate130 rows).surfaceBody
      ⟨"vmul_31","candidate_vmul_31",rows⟩ s t a b := by
  have leftSafe := safeOriginal130 rest rows s limits cap_vto_copy_32 cap_vto_copy_4 fit (fit.trans cap_vmul_31)
  have rightSafe := safeCandidate130 rest rows t limits cap_candidate_vto_copy_32 cap_candidate_vto_copy_4 fit (fit.trans cap_candidate_vmul_31)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal130 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate130 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_31" i=b.mem "candidate_vmul_31" i
    rw [ha,hb]
    exact values130 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal130 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate130 rest rows t r i outside

theorem pairedStage130 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_32 : 65536 ≤ limits "vto_copy_32") (cap_vto_copy_4 : 256 ≤ limits "vto_copy_4") (cap_candidate_vto_copy_32 : 65536 ≤ limits "candidate_vto_copy_32") (cap_candidate_vto_copy_4 : 256 ≤ limits "candidate_vto_copy_4") (cap_vmul_31 : 65536 ≤ limits "vmul_31") (cap_candidate_vmul_31 : 65536 ≤ limits "candidate_vmul_31") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_32" off = t.mem "candidate_vto_copy_32" off) (same1 : ∀ off, off < 256 → s.mem "vto_copy_4" off = t.mem "candidate_vto_copy_4" off) :
    ∃ a b, StageResult (model rest) limits original130.surfaceBody candidate130.surfaceBody written130 s t a b := by
  simpa only [widthOriginal130_exact,widthCandidate130_exact,written130] using
    pairedAt130 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_32 cap_vto_copy_4 cap_candidate_vto_copy_32 cap_candidate_vto_copy_4 cap_vmul_31 cap_candidate_vmul_31 same0 same1

#axiomsClean pairedAt130

#axiomsClean pairedStage130
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
