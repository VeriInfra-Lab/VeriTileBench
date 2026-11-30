import bench.pretrain_kernels.tasks.local_fused_hc_pre_dfn.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal21 (rows : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let vsigmoid_backward_1_ptr : RegionName := "vsigmoid_backward_1"
  let vmul_8_ptr : RegionName := "vmul_8"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = (tl.load($(vsigmoid_backward_1_ptr) + ((((r21_z / $(16384)) % $(2)) * $(16384)) + (((r21_z / $(4)) % $(4096)) * $(4)) + (r21_z % $(4))), dtype=tl.float32) * tl.load($(input2_ptr) + $(0), dtype=tl.float32))
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(vmul_8_ptr) + r21_z, r21_value)
  }

theorem widthOriginal21_exact : widthOriginal21 32768=original21 := rfl

def runOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal21 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "vsigmoid_backward_1") (lower1 : 2≤b "input2") (fit : rows≤32768) (out : rows≤b "vmul_8") :
    Safety.traceSafeList (model rest) b (widthOriginal21 rows).surfaceBody s := by
  simp [widthOriginal21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_8" ∨ rows ≤ i) :
    (runOriginal21 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal21]
  exact DenseRoundtrip.dense_frame rows "vmul_8" _ _ r i outside

#axiomsClean safeOriginal21
#axiomsClean frameOriginal21

def widthCandidate21 (rows : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let candidate_vsigmoid_backward_1_ptr : RegionName := "candidate_vsigmoid_backward_1"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = (tl.load($(candidate_vsigmoid_backward_1_ptr) + ((((r21_z / $(16384)) % $(2)) * $(16384)) + (((r21_z / $(4)) % $(4096)) * $(4)) + (r21_z % $(4))), dtype=tl.float32) * tl.load($(input2_ptr) + $(0), dtype=tl.float32))
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(candidate_vmul_8_ptr) + r21_z, r21_value)
  }

theorem widthCandidate21_exact : widthCandidate21 32768=candidate21 := rfl

def runCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate21 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "candidate_vsigmoid_backward_1") (lower1 : 2≤b "input2") (fit : rows≤32768) (out : rows≤b "candidate_vmul_8") :
    Safety.traceSafeList (model rest) b (widthCandidate21 rows).surfaceBody s := by
  simp [widthCandidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_8" ∨ rows ≤ i) :
    (runCandidate21 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate21]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_8" _ _ r i outside

#axiomsClean safeCandidate21
#axiomsClean frameCandidate21

theorem values21 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤32768)
    (same0 : ∀ off, off<32768 → s.mem "vsigmoid_backward_1" off=t.mem "candidate_vsigmoid_backward_1" off) (same1 : ∀ off, off<2 → s.mem "input2" off=t.mem "input2" off)
    (j : Fin rows) :
    (runOriginal21 rest rows s).val.mem "vmul_8" j.val =
      (runCandidate21 rest rows t).val.mem "candidate_vmul_8" j.val := by
  have inside := j.isLt
  simp only [runOriginal21,runCandidate21]
  rw [PointwiseScratch.dense_at rows "vmul_8" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_8" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values21

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written21 : RegionPair := ⟨"vmul_8","candidate_vmul_8",32768⟩

attribute [local irreducible] runOriginal21 runCandidate21 in
theorem pairedAt21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32768) (cap_vsigmoid_backward_1 : 32768 ≤ limits "vsigmoid_backward_1") (cap_input2 : 2 ≤ limits "input2") (cap_candidate_vsigmoid_backward_1 : 32768 ≤ limits "candidate_vsigmoid_backward_1") (cap_vmul_8 : 32768 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 32768 ≤ limits "candidate_vmul_8") (same0 : ∀ off, off < 32768 → s.mem "vsigmoid_backward_1" off = t.mem "candidate_vsigmoid_backward_1" off) (same1 : ∀ off, off < 2 → s.mem "input2" off = t.mem "input2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal21 rows).surfaceBody (widthCandidate21 rows).surfaceBody
      ⟨"vmul_8","candidate_vmul_8",rows⟩ s t a b := by
  have leftSafe := safeOriginal21 rest rows s limits cap_vsigmoid_backward_1 cap_input2 fit (fit.trans cap_vmul_8)
  have rightSafe := safeCandidate21 rest rows t limits cap_candidate_vsigmoid_backward_1 cap_input2 fit (fit.trans cap_candidate_vmul_8)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal21 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate21 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_8" i=b.mem "candidate_vmul_8" i
    rw [ha,hb]
    exact values21 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal21 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate21 rest rows t r i outside

theorem pairedStage21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsigmoid_backward_1 : 32768 ≤ limits "vsigmoid_backward_1") (cap_input2 : 2 ≤ limits "input2") (cap_candidate_vsigmoid_backward_1 : 32768 ≤ limits "candidate_vsigmoid_backward_1") (cap_vmul_8 : 32768 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 32768 ≤ limits "candidate_vmul_8") (same0 : ∀ off, off < 32768 → s.mem "vsigmoid_backward_1" off = t.mem "candidate_vsigmoid_backward_1" off) (same1 : ∀ off, off < 2 → s.mem "input2" off = t.mem "input2" off) :
    ∃ a b, StageResult (model rest) limits original21.surfaceBody candidate21.surfaceBody written21 s t a b := by
  simpa only [widthOriginal21_exact,widthCandidate21_exact,written21] using
    pairedAt21 rest limits s t 32768 (Nat.le_refl _) cap_vsigmoid_backward_1 cap_input2 cap_candidate_vsigmoid_backward_1 cap_vmul_8 cap_candidate_vmul_8 same0 same1

#axiomsClean pairedAt21

#axiomsClean pairedStage21
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
