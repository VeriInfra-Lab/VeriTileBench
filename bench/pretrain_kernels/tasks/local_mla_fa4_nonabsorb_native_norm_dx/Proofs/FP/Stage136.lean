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

def widthOriginal136 (rows : Nat) : ComputeKernel :=
  let vpow_3_ptr : RegionName := "vpow_3"
  let vmul_34_ptr : RegionName := "vmul_34"
  let vmul_35_ptr : RegionName := "vmul_35"
  triton {
    r136_z = tl.arange($(rows))
    r136_value = (tl.load($(vmul_34_ptr) + ((((r136_z / $(128)) % $(2)) * $(128)) + (r136_z % $(128))), dtype=tl.float32) * tl.load($(vpow_3_ptr) + ((((r136_z / $(128)) % $(2)) * $(128)) + (r136_z % $(128))), dtype=tl.float32))
    r136_value = r136_value.to(tl.float32)
    r136_value = tl.broadcast_to(r136_value, [$(rows)])
    tl.store($(vmul_35_ptr) + r136_z, r136_value)
  }

theorem widthOriginal136_exact : widthOriginal136 256=original136 := rfl

def runOriginal136 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal136 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal136,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal136 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vmul_34") (lower1 : 256≤b "vpow_3") (fit : rows≤256) (out : rows≤b "vmul_35") :
    Safety.traceSafeList (model rest) b (widthOriginal136 rows).surfaceBody s := by
  simp [widthOriginal136,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal136 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_35" ∨ rows ≤ i) :
    (runOriginal136 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal136]
  exact DenseRoundtrip.dense_frame rows "vmul_35" _ _ r i outside

#axiomsClean safeOriginal136
#axiomsClean frameOriginal136

def widthCandidate136 (rows : Nat) : ComputeKernel :=
  let candidate_vpow_3_ptr : RegionName := "candidate_vpow_3"
  let candidate_vmul_34_ptr : RegionName := "candidate_vmul_34"
  let candidate_vmul_35_ptr : RegionName := "candidate_vmul_35"
  triton {
    r136_z = tl.arange($(rows))
    r136_value = (tl.load($(candidate_vmul_34_ptr) + ((((r136_z / $(128)) % $(2)) * $(128)) + (r136_z % $(128))), dtype=tl.float32) * tl.load($(candidate_vpow_3_ptr) + ((((r136_z / $(128)) % $(2)) * $(128)) + (r136_z % $(128))), dtype=tl.float32))
    r136_value = r136_value.to(tl.float32)
    r136_value = tl.broadcast_to(r136_value, [$(rows)])
    tl.store($(candidate_vmul_35_ptr) + r136_z, r136_value)
  }

theorem widthCandidate136_exact : widthCandidate136 256=candidate136 := rfl

def runCandidate136 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate136 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate136,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate136 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "candidate_vmul_34") (lower1 : 256≤b "candidate_vpow_3") (fit : rows≤256) (out : rows≤b "candidate_vmul_35") :
    Safety.traceSafeList (model rest) b (widthCandidate136 rows).surfaceBody s := by
  simp [widthCandidate136,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate136 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_35" ∨ rows ≤ i) :
    (runCandidate136 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate136]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_35" _ _ r i outside

#axiomsClean safeCandidate136
#axiomsClean frameCandidate136

theorem values136 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<256 → s.mem "vmul_34" off=t.mem "candidate_vmul_34" off) (same1 : ∀ off, off<256 → s.mem "vpow_3" off=t.mem "candidate_vpow_3" off)
    (j : Fin rows) :
    (runOriginal136 rest rows s).val.mem "vmul_35" j.val =
      (runCandidate136 rest rows t).val.mem "candidate_vmul_35" j.val := by
  have inside := j.isLt
  simp only [runOriginal136,runCandidate136]
  rw [PointwiseScratch.dense_at rows "vmul_35" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_35" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values136

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written136 : RegionPair := ⟨"vmul_35","candidate_vmul_35",256⟩

attribute [local irreducible] runOriginal136 runCandidate136 in
theorem pairedAt136 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vmul_34 : 256 ≤ limits "vmul_34") (cap_vpow_3 : 256 ≤ limits "vpow_3") (cap_candidate_vmul_34 : 256 ≤ limits "candidate_vmul_34") (cap_candidate_vpow_3 : 256 ≤ limits "candidate_vpow_3") (cap_vmul_35 : 256 ≤ limits "vmul_35") (cap_candidate_vmul_35 : 256 ≤ limits "candidate_vmul_35") (same0 : ∀ off, off < 256 → s.mem "vmul_34" off = t.mem "candidate_vmul_34" off) (same1 : ∀ off, off < 256 → s.mem "vpow_3" off = t.mem "candidate_vpow_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal136 rows).surfaceBody (widthCandidate136 rows).surfaceBody
      ⟨"vmul_35","candidate_vmul_35",rows⟩ s t a b := by
  have leftSafe := safeOriginal136 rest rows s limits cap_vmul_34 cap_vpow_3 fit (fit.trans cap_vmul_35)
  have rightSafe := safeCandidate136 rest rows t limits cap_candidate_vmul_34 cap_candidate_vpow_3 fit (fit.trans cap_candidate_vmul_35)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal136 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate136 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_35" i=b.mem "candidate_vmul_35" i
    rw [ha,hb]
    exact values136 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal136 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate136 rest rows t r i outside

theorem pairedStage136 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_34 : 256 ≤ limits "vmul_34") (cap_vpow_3 : 256 ≤ limits "vpow_3") (cap_candidate_vmul_34 : 256 ≤ limits "candidate_vmul_34") (cap_candidate_vpow_3 : 256 ≤ limits "candidate_vpow_3") (cap_vmul_35 : 256 ≤ limits "vmul_35") (cap_candidate_vmul_35 : 256 ≤ limits "candidate_vmul_35") (same0 : ∀ off, off < 256 → s.mem "vmul_34" off = t.mem "candidate_vmul_34" off) (same1 : ∀ off, off < 256 → s.mem "vpow_3" off = t.mem "candidate_vpow_3" off) :
    ∃ a b, StageResult (model rest) limits original136.surfaceBody candidate136.surfaceBody written136 s t a b := by
  simpa only [widthOriginal136_exact,widthCandidate136_exact,written136] using
    pairedAt136 rest limits s t 256 (Nat.le_refl _) cap_vmul_34 cap_vpow_3 cap_candidate_vmul_34 cap_candidate_vpow_3 cap_vmul_35 cap_candidate_vmul_35 same0 same1

#axiomsClean pairedAt136

#axiomsClean pairedStage136
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
