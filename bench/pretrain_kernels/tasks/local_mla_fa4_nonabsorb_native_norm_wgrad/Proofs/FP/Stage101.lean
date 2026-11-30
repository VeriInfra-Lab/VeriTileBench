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

def widthOriginal101 (rows : Nat) : ComputeKernel :=
  let vmul_9_ptr : RegionName := "vmul_9"
  let vto_copy_31_ptr : RegionName := "vto_copy_31"
  let vmul_23_ptr : RegionName := "vmul_23"
  triton {
    r101_z = tl.arange($(rows))
    r101_value = (tl.load($(vto_copy_31_ptr) + ((((r101_z / $(32768)) % $(2)) * $(32768)) + (((r101_z / $(256)) % $(128)) * $(256)) + (r101_z % $(256))), dtype=tl.float32) * tl.load($(vmul_9_ptr) + ((((r101_z / $(32768)) % $(2)) * $(32768)) + (((r101_z / $(256)) % $(128)) * $(256)) + (r101_z % $(256))), dtype=tl.float32))
    r101_value = r101_value.to(tl.float32)
    r101_value = tl.broadcast_to(r101_value, [$(rows)])
    tl.store($(vmul_23_ptr) + r101_z, r101_value)
  }

theorem widthOriginal101_exact : widthOriginal101 65536=original101 := rfl

def runOriginal101 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal101 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal101,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal101 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vto_copy_31") (lower1 : 65536≤b "vmul_9") (fit : rows≤65536) (out : rows≤b "vmul_23") :
    Safety.traceSafeList (model rest) b (widthOriginal101 rows).surfaceBody s := by
  simp [widthOriginal101,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal101 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_23" ∨ rows ≤ i) :
    (runOriginal101 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal101]
  exact DenseRoundtrip.dense_frame rows "vmul_23" _ _ r i outside

#axiomsClean safeOriginal101
#axiomsClean frameOriginal101

def widthCandidate101 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  let candidate_vto_copy_31_ptr : RegionName := "candidate_vto_copy_31"
  let candidate_vmul_23_ptr : RegionName := "candidate_vmul_23"
  triton {
    r101_z = tl.arange($(rows))
    r101_value = (tl.load($(candidate_vto_copy_31_ptr) + ((((r101_z / $(32768)) % $(2)) * $(32768)) + (((r101_z / $(256)) % $(128)) * $(256)) + (r101_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vmul_9_ptr) + ((((r101_z / $(32768)) % $(2)) * $(32768)) + (((r101_z / $(256)) % $(128)) * $(256)) + (r101_z % $(256))), dtype=tl.float32))
    r101_value = r101_value.to(tl.float32)
    r101_value = tl.broadcast_to(r101_value, [$(rows)])
    tl.store($(candidate_vmul_23_ptr) + r101_z, r101_value)
  }

theorem widthCandidate101_exact : widthCandidate101 65536=candidate101 := rfl

def runCandidate101 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate101 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate101,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate101 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vto_copy_31") (lower1 : 65536≤b "candidate_vmul_9") (fit : rows≤65536) (out : rows≤b "candidate_vmul_23") :
    Safety.traceSafeList (model rest) b (widthCandidate101 rows).surfaceBody s := by
  simp [widthCandidate101,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate101 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_23" ∨ rows ≤ i) :
    (runCandidate101 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate101]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_23" _ _ r i outside

#axiomsClean safeCandidate101
#axiomsClean frameCandidate101

theorem values101 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_31" off=t.mem "candidate_vto_copy_31" off) (same1 : ∀ off, off<65536 → s.mem "vmul_9" off=t.mem "candidate_vmul_9" off)
    (j : Fin rows) :
    (runOriginal101 rest rows s).val.mem "vmul_23" j.val =
      (runCandidate101 rest rows t).val.mem "candidate_vmul_23" j.val := by
  have inside := j.isLt
  simp only [runOriginal101,runCandidate101]
  rw [PointwiseScratch.dense_at rows "vmul_23" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_23" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values101

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written101 : RegionPair := ⟨"vmul_23","candidate_vmul_23",65536⟩

attribute [local irreducible] runOriginal101 runCandidate101 in
theorem pairedAt101 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_31 : 65536 ≤ limits "vto_copy_31") (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_candidate_vto_copy_31 : 65536 ≤ limits "candidate_vto_copy_31") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (cap_vmul_23 : 65536 ≤ limits "vmul_23") (cap_candidate_vmul_23 : 65536 ≤ limits "candidate_vmul_23") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_31" off = t.mem "candidate_vto_copy_31" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_9" off = t.mem "candidate_vmul_9" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal101 rows).surfaceBody (widthCandidate101 rows).surfaceBody
      ⟨"vmul_23","candidate_vmul_23",rows⟩ s t a b := by
  have leftSafe := safeOriginal101 rest rows s limits cap_vto_copy_31 cap_vmul_9 fit (fit.trans cap_vmul_23)
  have rightSafe := safeCandidate101 rest rows t limits cap_candidate_vto_copy_31 cap_candidate_vmul_9 fit (fit.trans cap_candidate_vmul_23)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal101 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate101 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_23" i=b.mem "candidate_vmul_23" i
    rw [ha,hb]
    exact values101 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal101 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate101 rest rows t r i outside

theorem pairedStage101 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_31 : 65536 ≤ limits "vto_copy_31") (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_candidate_vto_copy_31 : 65536 ≤ limits "candidate_vto_copy_31") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (cap_vmul_23 : 65536 ≤ limits "vmul_23") (cap_candidate_vmul_23 : 65536 ≤ limits "candidate_vmul_23") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_31" off = t.mem "candidate_vto_copy_31" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_9" off = t.mem "candidate_vmul_9" off) :
    ∃ a b, StageResult (model rest) limits original101.surfaceBody candidate101.surfaceBody written101 s t a b := by
  simpa only [widthOriginal101_exact,widthCandidate101_exact,written101] using
    pairedAt101 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_31 cap_vmul_9 cap_candidate_vto_copy_31 cap_candidate_vmul_9 cap_vmul_23 cap_candidate_vmul_23 same0 same1

#axiomsClean pairedAt101

#axiomsClean pairedStage101
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
