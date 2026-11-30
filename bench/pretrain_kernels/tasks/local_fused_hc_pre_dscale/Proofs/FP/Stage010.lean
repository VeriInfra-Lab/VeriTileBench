import bench.pretrain_kernels.tasks.local_fused_hc_pre_dscale.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal10 (rows : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let vmul_ptr : RegionName := "vmul"
  let vmul_2_ptr : RegionName := "vmul_2"
  triton {
    r10_z = tl.arange($(rows))
    r10_value = (tl.load($(vmul_ptr) + ((((r10_z / $(16384)) % $(2)) * $(32768)) + (((r10_z / $(4)) % $(4096)) * $(8)) + (r10_z % $(4)) + $(4)), dtype=tl.float32) * tl.load($(input2_ptr) + $(1), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(rows)])
    tl.store($(vmul_2_ptr) + r10_z, r10_value)
  }

theorem widthOriginal10_exact : widthOriginal10 32768=original10 := rfl

def runOriginal10 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal10 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal10 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul") (lower1 : 2≤b "input2") (fit : rows≤32768) (out : rows≤b "vmul_2") :
    Safety.traceSafeList (model rest) b (widthOriginal10 rows).surfaceBody s := by
  simp [widthOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_2" ∨ rows ≤ i) :
    (runOriginal10 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal10]
  exact DenseRoundtrip.dense_frame rows "vmul_2" _ _ r i outside

#axiomsClean safeOriginal10
#axiomsClean frameOriginal10

def widthCandidate10 (rows : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  triton {
    r10_z = tl.arange($(rows))
    r10_value = (tl.load($(candidate_vmul_ptr) + ((((r10_z / $(16384)) % $(2)) * $(32768)) + (((r10_z / $(4)) % $(4096)) * $(8)) + (r10_z % $(4)) + $(4)), dtype=tl.float32) * tl.load($(input2_ptr) + $(1), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(rows)])
    tl.store($(candidate_vmul_2_ptr) + r10_z, r10_value)
  }

theorem widthCandidate10_exact : widthCandidate10 32768=candidate10 := rfl

def runCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate10 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul") (lower1 : 2≤b "input2") (fit : rows≤32768) (out : rows≤b "candidate_vmul_2") :
    Safety.traceSafeList (model rest) b (widthCandidate10 rows).surfaceBody s := by
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_2" ∨ rows ≤ i) :
    (runCandidate10 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate10]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_2" _ _ r i outside

#axiomsClean safeCandidate10
#axiomsClean frameCandidate10

theorem values10 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤32768)
    (same0 : ∀ off, off<65536 → s.mem "vmul" off=t.mem "candidate_vmul" off) (same1 : ∀ off, off<2 → s.mem "input2" off=t.mem "input2" off)
    (j : Fin rows) :
    (runOriginal10 rest rows s).val.mem "vmul_2" j.val =
      (runCandidate10 rest rows t).val.mem "candidate_vmul_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal10,runCandidate10]
  rw [PointwiseScratch.dense_at rows "vmul_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values10

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written10 : RegionPair := ⟨"vmul_2","candidate_vmul_2",32768⟩

attribute [local irreducible] runOriginal10 runCandidate10 in
theorem pairedAt10 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32768) (cap_vmul : 65536 ≤ limits "vmul") (cap_input2 : 2 ≤ limits "input2") (cap_candidate_vmul : 65536 ≤ limits "candidate_vmul") (cap_vmul_2 : 32768 ≤ limits "vmul_2") (cap_candidate_vmul_2 : 32768 ≤ limits "candidate_vmul_2") (same0 : ∀ off, off < 65536 → s.mem "vmul" off = t.mem "candidate_vmul" off) (same1 : ∀ off, off < 2 → s.mem "input2" off = t.mem "input2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal10 rows).surfaceBody (widthCandidate10 rows).surfaceBody
      ⟨"vmul_2","candidate_vmul_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal10 rest rows s limits cap_vmul cap_input2 fit (fit.trans cap_vmul_2)
  have rightSafe := safeCandidate10 rest rows t limits cap_candidate_vmul cap_input2 fit (fit.trans cap_candidate_vmul_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal10 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate10 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_2" i=b.mem "candidate_vmul_2" i
    rw [ha,hb]
    exact values10 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal10 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate10 rest rows t r i outside

theorem pairedStage10 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul : 65536 ≤ limits "vmul") (cap_input2 : 2 ≤ limits "input2") (cap_candidate_vmul : 65536 ≤ limits "candidate_vmul") (cap_vmul_2 : 32768 ≤ limits "vmul_2") (cap_candidate_vmul_2 : 32768 ≤ limits "candidate_vmul_2") (same0 : ∀ off, off < 65536 → s.mem "vmul" off = t.mem "candidate_vmul" off) (same1 : ∀ off, off < 2 → s.mem "input2" off = t.mem "input2" off) :
    ∃ a b, StageResult (model rest) limits original10.surfaceBody candidate10.surfaceBody written10 s t a b := by
  simpa only [widthOriginal10_exact,widthCandidate10_exact,written10] using
    pairedAt10 rest limits s t 32768 (Nat.le_refl _) cap_vmul cap_input2 cap_candidate_vmul cap_vmul_2 cap_candidate_vmul_2 same0 same1

#axiomsClean pairedAt10

#axiomsClean pairedStage10
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
