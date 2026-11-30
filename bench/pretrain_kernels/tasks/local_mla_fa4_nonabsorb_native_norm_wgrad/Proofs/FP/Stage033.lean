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

def widthOriginal33 (rows : Nat) : ComputeKernel :=
  let vto_copy_16_ptr : RegionName := "vto_copy_16"
  let vmul_9_ptr : RegionName := "vmul_9"
  let vmul_10_ptr : RegionName := "vmul_10"
  triton {
    r33_z = tl.arange($(rows))
    r33_value = (tl.cast(tl.load($(vto_copy_16_ptr) + (r33_z % $(256)), dtype=tl.bfloat16), tl.float32) * tl.load($(vmul_9_ptr) + ((((r33_z / $(32768)) % $(2)) * $(32768)) + (((r33_z / $(256)) % $(128)) * $(256)) + (r33_z % $(256))), dtype=tl.float32))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(rows)])
    tl.store($(vmul_10_ptr) + r33_z, r33_value)
  }

theorem widthOriginal33_exact : widthOriginal33 65536=original33 := rfl

def runOriginal33 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal33 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal33 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vto_copy_16") (lower1 : 65536≤b "vmul_9") (fit : rows≤65536) (out : rows≤b "vmul_10") :
    Safety.traceSafeList (model rest) b (widthOriginal33 rows).surfaceBody s := by
  simp [widthOriginal33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal33 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_10" ∨ rows ≤ i) :
    (runOriginal33 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal33]
  exact DenseRoundtrip.dense_frame rows "vmul_10" _ _ r i outside

#axiomsClean safeOriginal33
#axiomsClean frameOriginal33

def widthCandidate33 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_16_ptr : RegionName := "candidate_vto_copy_16"
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  triton {
    r33_z = tl.arange($(rows))
    r33_value = (tl.load($(candidate_vmul_9_ptr) + ((((r33_z / $(32768)) % $(2)) * $(32768)) + (((r33_z / $(256)) % $(128)) * $(256)) + (r33_z % $(256))), dtype=tl.float32) * tl.cast(tl.load($(candidate_vto_copy_16_ptr) + (r33_z % $(256)), dtype=tl.bfloat16), tl.float32))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(rows)])
    tl.store($(candidate_vmul_10_ptr) + r33_z, r33_value)
  }

theorem widthCandidate33_exact : widthCandidate33 65536=candidate33 := rfl

def runCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate33 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_9") (lower1 : 256≤b "candidate_vto_copy_16") (fit : rows≤65536) (out : rows≤b "candidate_vmul_10") :
    Safety.traceSafeList (model rest) b (widthCandidate33 rows).surfaceBody s := by
  simp [widthCandidate33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate33 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_10" ∨ rows ≤ i) :
    (runCandidate33 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate33]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_10" _ _ r i outside

#axiomsClean safeCandidate33
#axiomsClean frameCandidate33

theorem values33 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<256 → s.mem "vto_copy_16" off=t.mem "candidate_vto_copy_16" off) (same1 : ∀ off, off<65536 → s.mem "vmul_9" off=t.mem "candidate_vmul_9" off)
    (j : Fin rows) :
    (runOriginal33 rest rows s).val.mem "vmul_10" j.val =
      (runCandidate33 rest rows t).val.mem "candidate_vmul_10" j.val := by
  have inside := j.isLt
  simp only [runOriginal33,runCandidate33]
  rw [PointwiseScratch.dense_at rows "vmul_10" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_10" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  rw [mul_comm rest]

#axiomsClean values33

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written33 : RegionPair := ⟨"vmul_10","candidate_vmul_10",65536⟩

attribute [local irreducible] runOriginal33 runCandidate33 in
theorem pairedAt33 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_16 : 256 ≤ limits "vto_copy_16") (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (cap_candidate_vto_copy_16 : 256 ≤ limits "candidate_vto_copy_16") (cap_vmul_10 : 65536 ≤ limits "vmul_10") (cap_candidate_vmul_10 : 65536 ≤ limits "candidate_vmul_10") (same0 : ∀ off, off < 256 → s.mem "vto_copy_16" off = t.mem "candidate_vto_copy_16" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_9" off = t.mem "candidate_vmul_9" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal33 rows).surfaceBody (widthCandidate33 rows).surfaceBody
      ⟨"vmul_10","candidate_vmul_10",rows⟩ s t a b := by
  have leftSafe := safeOriginal33 rest rows s limits cap_vto_copy_16 cap_vmul_9 fit (fit.trans cap_vmul_10)
  have rightSafe := safeCandidate33 rest rows t limits cap_candidate_vmul_9 cap_candidate_vto_copy_16 fit (fit.trans cap_candidate_vmul_10)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal33 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate33 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_10" i=b.mem "candidate_vmul_10" i
    rw [ha,hb]
    exact values33 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal33 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate33 rest rows t r i outside

theorem pairedStage33 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_16 : 256 ≤ limits "vto_copy_16") (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (cap_candidate_vto_copy_16 : 256 ≤ limits "candidate_vto_copy_16") (cap_vmul_10 : 65536 ≤ limits "vmul_10") (cap_candidate_vmul_10 : 65536 ≤ limits "candidate_vmul_10") (same0 : ∀ off, off < 256 → s.mem "vto_copy_16" off = t.mem "candidate_vto_copy_16" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_9" off = t.mem "candidate_vmul_9" off) :
    ∃ a b, StageResult (model rest) limits original33.surfaceBody candidate33.surfaceBody written33 s t a b := by
  simpa only [widthOriginal33_exact,widthCandidate33_exact,written33] using
    pairedAt33 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_16 cap_vmul_9 cap_candidate_vmul_9 cap_candidate_vto_copy_16 cap_vmul_10 cap_candidate_vmul_10 same0 same1

#axiomsClean pairedAt33

#axiomsClean pairedStage33
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
