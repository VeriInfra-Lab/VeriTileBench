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

def widthOriginal153 (rows : Nat) : ComputeKernel :=
  let vpow_5_ptr : RegionName := "vpow_5"
  let vmul_41_ptr : RegionName := "vmul_41"
  let vmul_42_ptr : RegionName := "vmul_42"
  triton {
    r153_z = tl.arange($(rows))
    r153_value = (tl.load($(vmul_41_ptr) + ((((r153_z / $(128)) % $(2)) * $(128)) + (r153_z % $(128))), dtype=tl.float32) * tl.load($(vpow_5_ptr) + ((((r153_z / $(128)) % $(2)) * $(128)) + (r153_z % $(128))), dtype=tl.float32))
    r153_value = r153_value.to(tl.float32)
    r153_value = tl.broadcast_to(r153_value, [$(rows)])
    tl.store($(vmul_42_ptr) + r153_z, r153_value)
  }

theorem widthOriginal153_exact : widthOriginal153 256=original153 := rfl

def runOriginal153 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal153 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal153,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal153 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vmul_41") (lower1 : 256≤b "vpow_5") (fit : rows≤256) (out : rows≤b "vmul_42") :
    Safety.traceSafeList (model rest) b (widthOriginal153 rows).surfaceBody s := by
  simp [widthOriginal153,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal153 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_42" ∨ rows ≤ i) :
    (runOriginal153 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal153]
  exact DenseRoundtrip.dense_frame rows "vmul_42" _ _ r i outside

#axiomsClean safeOriginal153
#axiomsClean frameOriginal153

def widthCandidate153 (rows : Nat) : ComputeKernel :=
  let candidate_vpow_5_ptr : RegionName := "candidate_vpow_5"
  let candidate_vmul_41_ptr : RegionName := "candidate_vmul_41"
  let candidate_vmul_42_ptr : RegionName := "candidate_vmul_42"
  triton {
    r153_z = tl.arange($(rows))
    r153_value = (tl.load($(candidate_vmul_41_ptr) + ((((r153_z / $(128)) % $(2)) * $(128)) + (r153_z % $(128))), dtype=tl.float32) * tl.load($(candidate_vpow_5_ptr) + ((((r153_z / $(128)) % $(2)) * $(128)) + (r153_z % $(128))), dtype=tl.float32))
    r153_value = r153_value.to(tl.float32)
    r153_value = tl.broadcast_to(r153_value, [$(rows)])
    tl.store($(candidate_vmul_42_ptr) + r153_z, r153_value)
  }

theorem widthCandidate153_exact : widthCandidate153 256=candidate153 := rfl

def runCandidate153 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate153 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate153,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate153 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "candidate_vmul_41") (lower1 : 256≤b "candidate_vpow_5") (fit : rows≤256) (out : rows≤b "candidate_vmul_42") :
    Safety.traceSafeList (model rest) b (widthCandidate153 rows).surfaceBody s := by
  simp [widthCandidate153,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate153 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_42" ∨ rows ≤ i) :
    (runCandidate153 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate153]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_42" _ _ r i outside

#axiomsClean safeCandidate153
#axiomsClean frameCandidate153

theorem values153 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<256 → s.mem "vmul_41" off=t.mem "candidate_vmul_41" off) (same1 : ∀ off, off<256 → s.mem "vpow_5" off=t.mem "candidate_vpow_5" off)
    (j : Fin rows) :
    (runOriginal153 rest rows s).val.mem "vmul_42" j.val =
      (runCandidate153 rest rows t).val.mem "candidate_vmul_42" j.val := by
  have inside := j.isLt
  simp only [runOriginal153,runCandidate153]
  rw [PointwiseScratch.dense_at rows "vmul_42" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_42" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values153

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written153 : RegionPair := ⟨"vmul_42","candidate_vmul_42",256⟩

attribute [local irreducible] runOriginal153 runCandidate153 in
theorem pairedAt153 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vmul_41 : 256 ≤ limits "vmul_41") (cap_vpow_5 : 256 ≤ limits "vpow_5") (cap_candidate_vmul_41 : 256 ≤ limits "candidate_vmul_41") (cap_candidate_vpow_5 : 256 ≤ limits "candidate_vpow_5") (cap_vmul_42 : 256 ≤ limits "vmul_42") (cap_candidate_vmul_42 : 256 ≤ limits "candidate_vmul_42") (same0 : ∀ off, off < 256 → s.mem "vmul_41" off = t.mem "candidate_vmul_41" off) (same1 : ∀ off, off < 256 → s.mem "vpow_5" off = t.mem "candidate_vpow_5" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal153 rows).surfaceBody (widthCandidate153 rows).surfaceBody
      ⟨"vmul_42","candidate_vmul_42",rows⟩ s t a b := by
  have leftSafe := safeOriginal153 rest rows s limits cap_vmul_41 cap_vpow_5 fit (fit.trans cap_vmul_42)
  have rightSafe := safeCandidate153 rest rows t limits cap_candidate_vmul_41 cap_candidate_vpow_5 fit (fit.trans cap_candidate_vmul_42)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal153 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate153 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_42" i=b.mem "candidate_vmul_42" i
    rw [ha,hb]
    exact values153 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal153 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate153 rest rows t r i outside

theorem pairedStage153 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_41 : 256 ≤ limits "vmul_41") (cap_vpow_5 : 256 ≤ limits "vpow_5") (cap_candidate_vmul_41 : 256 ≤ limits "candidate_vmul_41") (cap_candidate_vpow_5 : 256 ≤ limits "candidate_vpow_5") (cap_vmul_42 : 256 ≤ limits "vmul_42") (cap_candidate_vmul_42 : 256 ≤ limits "candidate_vmul_42") (same0 : ∀ off, off < 256 → s.mem "vmul_41" off = t.mem "candidate_vmul_41" off) (same1 : ∀ off, off < 256 → s.mem "vpow_5" off = t.mem "candidate_vpow_5" off) :
    ∃ a b, StageResult (model rest) limits original153.surfaceBody candidate153.surfaceBody written153 s t a b := by
  simpa only [widthOriginal153_exact,widthCandidate153_exact,written153] using
    pairedAt153 rest limits s t 256 (Nat.le_refl _) cap_vmul_41 cap_vpow_5 cap_candidate_vmul_41 cap_candidate_vpow_5 cap_vmul_42 cap_candidate_vmul_42 same0 same1

#axiomsClean pairedAt153

#axiomsClean pairedStage153
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
