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
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal40 (rows : Nat) : ComputeKernel :=
  let vmul_13_ptr : RegionName := "vmul_13"
  let vmul_14_ptr : RegionName := "vmul_14"
  let vadd_4_ptr : RegionName := "vadd_4"
  triton {
    r40_z = tl.arange($(rows))
    r40_value = (tl.load($(vmul_13_ptr) + ((((r40_z / $(32768)) % $(2)) * $(32768)) + (((r40_z / $(4096)) % $(8)) * $(4096)) + (((r40_z / $(32)) % $(128)) * $(32)) + (r40_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_14_ptr) + ((((r40_z / $(32768)) % $(2)) * $(32768)) + (((r40_z / $(4096)) % $(8)) * $(4096)) + (((r40_z / $(32)) % $(128)) * $(32)) + (r40_z % $(32))), dtype=tl.bfloat16))
    r40_value = r40_value.to(tl.bfloat16)
    r40_value = tl.broadcast_to(r40_value, [$(rows)])
    tl.store($(vadd_4_ptr) + r40_z, r40_value)
  }

theorem widthOriginal40_exact : widthOriginal40 65536=original40 := rfl

def runOriginal40 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal40 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal40,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal40 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_13") (lower1 : 65536≤b "vmul_14") (fit : rows≤65536) (out : rows≤b "vadd_4") :
    Safety.traceSafeList (model rest) b (widthOriginal40 rows).surfaceBody s := by
  simp [widthOriginal40,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try have sized := j.isLt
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

theorem frameOriginal40 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_4" ∨ rows ≤ i) :
    (runOriginal40 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal40]
  exact DenseRoundtrip.dense_frame rows "vadd_4" _ _ r i outside

#axiomsClean safeOriginal40
#axiomsClean frameOriginal40

def widthCandidate40 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_13_ptr : RegionName := "candidate_vmul_13"
  let candidate_vmul_14_ptr : RegionName := "candidate_vmul_14"
  let candidate_vadd_4_ptr : RegionName := "candidate_vadd_4"
  triton {
    r40_z = tl.arange($(rows))
    r40_value = (tl.load($(candidate_vmul_13_ptr) + ((((r40_z / $(32768)) % $(2)) * $(32768)) + (((r40_z / $(4096)) % $(8)) * $(4096)) + (((r40_z / $(32)) % $(128)) * $(32)) + (r40_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_14_ptr) + ((((r40_z / $(32768)) % $(2)) * $(32768)) + (((r40_z / $(4096)) % $(8)) * $(4096)) + (((r40_z / $(32)) % $(128)) * $(32)) + (r40_z % $(32))), dtype=tl.bfloat16))
    r40_value = r40_value.to(tl.bfloat16)
    r40_value = tl.broadcast_to(r40_value, [$(rows)])
    tl.store($(candidate_vadd_4_ptr) + r40_z, r40_value)
  }

theorem widthCandidate40_exact : widthCandidate40 65536=candidate40 := rfl

def runCandidate40 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate40 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate40,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate40 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_13") (lower1 : 65536≤b "candidate_vmul_14") (fit : rows≤65536) (out : rows≤b "candidate_vadd_4") :
    Safety.traceSafeList (model rest) b (widthCandidate40 rows).surfaceBody s := by
  simp [widthCandidate40,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try have sized := j.isLt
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

theorem frameCandidate40 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_4" ∨ rows ≤ i) :
    (runCandidate40 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate40]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_4" _ _ r i outside

#axiomsClean safeCandidate40
#axiomsClean frameCandidate40

theorem values40 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_13" off=t.mem "candidate_vmul_13" off) (same1 : ∀ off, off<65536 → s.mem "vmul_14" off=t.mem "candidate_vmul_14" off)
    (j : Fin rows) :
    (runOriginal40 rest rows s).val.mem "vadd_4" j.val =
      (runCandidate40 rest rows t).val.mem "candidate_vadd_4" j.val := by
  have inside := j.isLt
  simp only [runOriginal40,runCandidate40]
  rw [PointwiseScratch.dense_at rows "vadd_4" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_4" _ _ _ inside]
  dsimp only
  simp (disch := omega) only [same0,same1]

#axiomsClean values40

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written40 : RegionPair := ⟨"vadd_4","candidate_vadd_4",65536⟩

attribute [local irreducible] runOriginal40 runCandidate40 in
theorem pairedAt40 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_13 : 65536 ≤ limits "vmul_13") (cap_vmul_14 : 65536 ≤ limits "vmul_14") (cap_candidate_vmul_13 : 65536 ≤ limits "candidate_vmul_13") (cap_candidate_vmul_14 : 65536 ≤ limits "candidate_vmul_14") (cap_vadd_4 : 65536 ≤ limits "vadd_4") (cap_candidate_vadd_4 : 65536 ≤ limits "candidate_vadd_4") (same0 : ∀ off, off < 65536 → s.mem "vmul_13" off = t.mem "candidate_vmul_13" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_14" off = t.mem "candidate_vmul_14" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal40 rows).surfaceBody (widthCandidate40 rows).surfaceBody
      ⟨"vadd_4","candidate_vadd_4",rows⟩ s t a b := by
  have leftSafe := safeOriginal40 rest rows s limits cap_vmul_13 cap_vmul_14 fit (fit.trans cap_vadd_4)
  have rightSafe := safeCandidate40 rest rows t limits cap_candidate_vmul_13 cap_candidate_vmul_14 fit (fit.trans cap_candidate_vadd_4)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal40 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate40 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_4" i=b.mem "candidate_vadd_4" i
    rw [ha,hb]
    exact values40 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal40 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate40 rest rows t r i outside

theorem pairedStage40 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_13 : 65536 ≤ limits "vmul_13") (cap_vmul_14 : 65536 ≤ limits "vmul_14") (cap_candidate_vmul_13 : 65536 ≤ limits "candidate_vmul_13") (cap_candidate_vmul_14 : 65536 ≤ limits "candidate_vmul_14") (cap_vadd_4 : 65536 ≤ limits "vadd_4") (cap_candidate_vadd_4 : 65536 ≤ limits "candidate_vadd_4") (same0 : ∀ off, off < 65536 → s.mem "vmul_13" off = t.mem "candidate_vmul_13" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_14" off = t.mem "candidate_vmul_14" off) :
    ∃ a b, StageResult (model rest) limits original40.surfaceBody candidate40.surfaceBody written40 s t a b := by
  simpa only [widthOriginal40_exact,widthCandidate40_exact,written40] using
    pairedAt40 rest limits s t 65536 (Nat.le_refl _) cap_vmul_13 cap_vmul_14 cap_candidate_vmul_13 cap_candidate_vmul_14 cap_vadd_4 cap_candidate_vadd_4 same0 same1

#axiomsClean pairedAt40

#axiomsClean pairedStage40
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
