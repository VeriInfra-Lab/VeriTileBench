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

def widthOriginal23 (rows : Nat) : ComputeKernel :=
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vmul_7_ptr : RegionName := "vmul_7"
  let vmul_8_ptr : RegionName := "vmul_8"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = (tl.cast(tl.load($(vto_copy_1_ptr) + (r23_z % $(256)), dtype=tl.bfloat16), tl.float32) * tl.load($(vmul_7_ptr) + ((((r23_z / $(32768)) % $(2)) * $(32768)) + (((r23_z / $(256)) % $(128)) * $(256)) + (r23_z % $(256))), dtype=tl.float32))
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(vmul_8_ptr) + r23_z, r23_value)
  }

theorem widthOriginal23_exact : widthOriginal23 65536=original23 := rfl

def runOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal23 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vto_copy_1") (lower1 : 65536≤b "vmul_7") (fit : rows≤65536) (out : rows≤b "vmul_8") :
    Safety.traceSafeList (model rest) b (widthOriginal23 rows).surfaceBody s := by
  simp [widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_8" ∨ rows ≤ i) :
    (runOriginal23 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal23]
  exact DenseRoundtrip.dense_frame rows "vmul_8" _ _ r i outside

#axiomsClean safeOriginal23
#axiomsClean frameOriginal23

def widthCandidate23 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = (tl.load($(candidate_vmul_7_ptr) + ((((r23_z / $(32768)) % $(2)) * $(32768)) + (((r23_z / $(256)) % $(128)) * $(256)) + (r23_z % $(256))), dtype=tl.float32) * tl.cast(tl.load($(candidate_vto_copy_1_ptr) + (r23_z % $(256)), dtype=tl.bfloat16), tl.float32))
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(candidate_vmul_8_ptr) + r23_z, r23_value)
  }

theorem widthCandidate23_exact : widthCandidate23 65536=candidate23 := rfl

def runCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate23 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_7") (lower1 : 256≤b "candidate_vto_copy_1") (fit : rows≤65536) (out : rows≤b "candidate_vmul_8") :
    Safety.traceSafeList (model rest) b (widthCandidate23 rows).surfaceBody s := by
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_8" ∨ rows ≤ i) :
    (runCandidate23 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate23]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_8" _ _ r i outside

#axiomsClean safeCandidate23
#axiomsClean frameCandidate23

theorem values23 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<256 → s.mem "vto_copy_1" off=t.mem "candidate_vto_copy_1" off) (same1 : ∀ off, off<65536 → s.mem "vmul_7" off=t.mem "candidate_vmul_7" off)
    (j : Fin rows) :
    (runOriginal23 rest rows s).val.mem "vmul_8" j.val =
      (runCandidate23 rest rows t).val.mem "candidate_vmul_8" j.val := by
  have inside := j.isLt
  simp only [runOriginal23,runCandidate23]
  rw [PointwiseScratch.dense_at rows "vmul_8" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_8" _ _ _ inside]
  dsimp only
  simp (disch := omega) only [same0,same1]
  rw [mul_comm rest]

#axiomsClean values23

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written23 : RegionPair := ⟨"vmul_8","candidate_vmul_8",65536⟩

attribute [local irreducible] runOriginal23 runCandidate23 in
theorem pairedAt23 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_1 : 256 ≤ limits "vto_copy_1") (cap_vmul_7 : 65536 ≤ limits "vmul_7") (cap_candidate_vmul_7 : 65536 ≤ limits "candidate_vmul_7") (cap_candidate_vto_copy_1 : 256 ≤ limits "candidate_vto_copy_1") (cap_vmul_8 : 65536 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 65536 ≤ limits "candidate_vmul_8") (same0 : ∀ off, off < 256 → s.mem "vto_copy_1" off = t.mem "candidate_vto_copy_1" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_7" off = t.mem "candidate_vmul_7" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal23 rows).surfaceBody (widthCandidate23 rows).surfaceBody
      ⟨"vmul_8","candidate_vmul_8",rows⟩ s t a b := by
  have leftSafe := safeOriginal23 rest rows s limits cap_vto_copy_1 cap_vmul_7 fit (fit.trans cap_vmul_8)
  have rightSafe := safeCandidate23 rest rows t limits cap_candidate_vmul_7 cap_candidate_vto_copy_1 fit (fit.trans cap_candidate_vmul_8)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal23 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate23 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_8" i=b.mem "candidate_vmul_8" i
    rw [ha,hb]
    exact values23 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal23 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate23 rest rows t r i outside

theorem pairedStage23 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_1 : 256 ≤ limits "vto_copy_1") (cap_vmul_7 : 65536 ≤ limits "vmul_7") (cap_candidate_vmul_7 : 65536 ≤ limits "candidate_vmul_7") (cap_candidate_vto_copy_1 : 256 ≤ limits "candidate_vto_copy_1") (cap_vmul_8 : 65536 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 65536 ≤ limits "candidate_vmul_8") (same0 : ∀ off, off < 256 → s.mem "vto_copy_1" off = t.mem "candidate_vto_copy_1" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_7" off = t.mem "candidate_vmul_7" off) :
    ∃ a b, StageResult (model rest) limits original23.surfaceBody candidate23.surfaceBody written23 s t a b := by
  simpa only [widthOriginal23_exact,widthCandidate23_exact,written23] using
    pairedAt23 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_1 cap_vmul_7 cap_candidate_vmul_7 cap_candidate_vto_copy_1 cap_vmul_8 cap_candidate_vmul_8 same0 same1

#axiomsClean pairedAt23

#axiomsClean pairedStage23
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
