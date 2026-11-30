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

def widthOriginal32 (rows : Nat) : ComputeKernel :=
  let vto_copy_19_ptr : RegionName := "vto_copy_19"
  let vrsqrt_1_ptr : RegionName := "vrsqrt_1"
  let vmul_9_ptr : RegionName := "vmul_9"
  triton {
    r32_z = tl.arange($(rows))
    r32_value = (tl.load($(vto_copy_19_ptr) + ((((r32_z / $(32768)) % $(2)) * $(32768)) + (((r32_z / $(256)) % $(128)) * $(256)) + (r32_z % $(256))), dtype=tl.float32) * tl.load($(vrsqrt_1_ptr) + ((((r32_z / $(32768)) % $(2)) * $(128)) + ((r32_z / $(256)) % $(128))), dtype=tl.float32))
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(rows)])
    tl.store($(vmul_9_ptr) + r32_z, r32_value)
  }

theorem widthOriginal32_exact : widthOriginal32 65536=original32 := rfl

def runOriginal32 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal32 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal32 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vto_copy_19") (lower1 : 256≤b "vrsqrt_1") (fit : rows≤65536) (out : rows≤b "vmul_9") :
    Safety.traceSafeList (model rest) b (widthOriginal32 rows).surfaceBody s := by
  simp [widthOriginal32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal32 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_9" ∨ rows ≤ i) :
    (runOriginal32 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal32]
  exact DenseRoundtrip.dense_frame rows "vmul_9" _ _ r i outside

#axiomsClean safeOriginal32
#axiomsClean frameOriginal32

def widthCandidate32 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_19_ptr : RegionName := "candidate_vto_copy_19"
  let candidate_vrsqrt_1_ptr : RegionName := "candidate_vrsqrt_1"
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  triton {
    r32_z = tl.arange($(rows))
    r32_value = (tl.load($(candidate_vto_copy_19_ptr) + ((((r32_z / $(32768)) % $(2)) * $(32768)) + (((r32_z / $(256)) % $(128)) * $(256)) + (r32_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vrsqrt_1_ptr) + ((((r32_z / $(32768)) % $(2)) * $(128)) + ((r32_z / $(256)) % $(128))), dtype=tl.float32))
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(rows)])
    tl.store($(candidate_vmul_9_ptr) + r32_z, r32_value)
  }

theorem widthCandidate32_exact : widthCandidate32 65536=candidate32 := rfl

def runCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate32 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vto_copy_19") (lower1 : 256≤b "candidate_vrsqrt_1") (fit : rows≤65536) (out : rows≤b "candidate_vmul_9") :
    Safety.traceSafeList (model rest) b (widthCandidate32 rows).surfaceBody s := by
  simp [widthCandidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_9" ∨ rows ≤ i) :
    (runCandidate32 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate32]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_9" _ _ r i outside

#axiomsClean safeCandidate32
#axiomsClean frameCandidate32

theorem values32 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_19" off=t.mem "candidate_vto_copy_19" off) (same1 : ∀ off, off<256 → s.mem "vrsqrt_1" off=t.mem "candidate_vrsqrt_1" off)
    (j : Fin rows) :
    (runOriginal32 rest rows s).val.mem "vmul_9" j.val =
      (runCandidate32 rest rows t).val.mem "candidate_vmul_9" j.val := by
  have inside := j.isLt
  simp only [runOriginal32,runCandidate32]
  rw [PointwiseScratch.dense_at rows "vmul_9" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_9" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values32

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written32 : RegionPair := ⟨"vmul_9","candidate_vmul_9",65536⟩

attribute [local irreducible] runOriginal32 runCandidate32 in
theorem pairedAt32 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_19 : 65536 ≤ limits "vto_copy_19") (cap_vrsqrt_1 : 256 ≤ limits "vrsqrt_1") (cap_candidate_vto_copy_19 : 65536 ≤ limits "candidate_vto_copy_19") (cap_candidate_vrsqrt_1 : 256 ≤ limits "candidate_vrsqrt_1") (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_19" off = t.mem "candidate_vto_copy_19" off) (same1 : ∀ off, off < 256 → s.mem "vrsqrt_1" off = t.mem "candidate_vrsqrt_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal32 rows).surfaceBody (widthCandidate32 rows).surfaceBody
      ⟨"vmul_9","candidate_vmul_9",rows⟩ s t a b := by
  have leftSafe := safeOriginal32 rest rows s limits cap_vto_copy_19 cap_vrsqrt_1 fit (fit.trans cap_vmul_9)
  have rightSafe := safeCandidate32 rest rows t limits cap_candidate_vto_copy_19 cap_candidate_vrsqrt_1 fit (fit.trans cap_candidate_vmul_9)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal32 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate32 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_9" i=b.mem "candidate_vmul_9" i
    rw [ha,hb]
    exact values32 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal32 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate32 rest rows t r i outside

theorem pairedStage32 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_19 : 65536 ≤ limits "vto_copy_19") (cap_vrsqrt_1 : 256 ≤ limits "vrsqrt_1") (cap_candidate_vto_copy_19 : 65536 ≤ limits "candidate_vto_copy_19") (cap_candidate_vrsqrt_1 : 256 ≤ limits "candidate_vrsqrt_1") (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_19" off = t.mem "candidate_vto_copy_19" off) (same1 : ∀ off, off < 256 → s.mem "vrsqrt_1" off = t.mem "candidate_vrsqrt_1" off) :
    ∃ a b, StageResult (model rest) limits original32.surfaceBody candidate32.surfaceBody written32 s t a b := by
  simpa only [widthOriginal32_exact,widthCandidate32_exact,written32] using
    pairedAt32 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_19 cap_vrsqrt_1 cap_candidate_vto_copy_19 cap_candidate_vrsqrt_1 cap_vmul_9 cap_candidate_vmul_9 same0 same1

#axiomsClean pairedAt32

#axiomsClean pairedStage32
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
