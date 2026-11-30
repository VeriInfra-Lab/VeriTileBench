import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal16 (rows : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let vsigmoid_backward_ptr : RegionName := "vsigmoid_backward"
  let vmul_5_ptr : RegionName := "vmul_5"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = (tl.load($(vsigmoid_backward_ptr) + ((((r16_z / $(32768)) % $(2)) * $(32768)) + (((r16_z / $(8)) % $(4096)) * $(8)) + (r16_z % $(8))), dtype=tl.float32) * tl.load($(input2_ptr) + $(0), dtype=tl.float32))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(vmul_5_ptr) + r16_z, r16_value)
  }

theorem widthOriginal16_exact : widthOriginal16 65536=original16 := rfl

def runOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vsigmoid_backward") (lower1 : 1≤b "input2") (fit : rows≤65536) (out : rows≤b "vmul_5") :
    Safety.traceSafeList (model rest) b (widthOriginal16 rows).surfaceBody s := by
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_5" ∨ rows ≤ i) :
    (runOriginal16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal16]
  exact DenseRoundtrip.dense_frame rows "vmul_5" _ _ r i outside

#axiomsClean safeOriginal16
#axiomsClean frameOriginal16

def widthCandidate16 (rows : Nat) : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let candidate_vsigmoid_backward_ptr : RegionName := "candidate_vsigmoid_backward"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = (tl.load($(candidate_vsigmoid_backward_ptr) + ((((r16_z / $(32768)) % $(2)) * $(32768)) + (((r16_z / $(8)) % $(4096)) * $(8)) + (r16_z % $(8))), dtype=tl.float32) * tl.load($(input2_ptr) + $(0), dtype=tl.float32))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(candidate_vmul_5_ptr) + r16_z, r16_value)
  }

theorem widthCandidate16_exact : widthCandidate16 65536=candidate16 := rfl

def runCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vsigmoid_backward") (lower1 : 1≤b "input2") (fit : rows≤65536) (out : rows≤b "candidate_vmul_5") :
    Safety.traceSafeList (model rest) b (widthCandidate16 rows).surfaceBody s := by
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_5" ∨ rows ≤ i) :
    (runCandidate16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate16]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_5" _ _ r i outside

#axiomsClean safeCandidate16
#axiomsClean frameCandidate16

theorem values16 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vsigmoid_backward" off=t.mem "candidate_vsigmoid_backward" off) (same1 : ∀ off, off<1 → s.mem "input2" off=t.mem "input2" off)
    (j : Fin rows) :
    (runOriginal16 rest rows s).val.mem "vmul_5" j.val =
      (runCandidate16 rest rows t).val.mem "candidate_vmul_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal16,runCandidate16]
  rw [PointwiseScratch.dense_at rows "vmul_5" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values16

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written16 : RegionPair := ⟨"vmul_5","candidate_vmul_5",65536⟩

attribute [local irreducible] runOriginal16 runCandidate16 in
theorem pairedAt16 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vsigmoid_backward : 65536 ≤ limits "vsigmoid_backward") (cap_input2 : 1 ≤ limits "input2") (cap_candidate_vsigmoid_backward : 65536 ≤ limits "candidate_vsigmoid_backward") (cap_vmul_5 : 65536 ≤ limits "vmul_5") (cap_candidate_vmul_5 : 65536 ≤ limits "candidate_vmul_5") (same0 : ∀ off, off < 65536 → s.mem "vsigmoid_backward" off = t.mem "candidate_vsigmoid_backward" off) (same1 : ∀ off, off < 1 → s.mem "input2" off = t.mem "input2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal16 rows).surfaceBody (widthCandidate16 rows).surfaceBody
      ⟨"vmul_5","candidate_vmul_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal16 rest rows s limits cap_vsigmoid_backward cap_input2 fit (fit.trans cap_vmul_5)
  have rightSafe := safeCandidate16 rest rows t limits cap_candidate_vsigmoid_backward cap_input2 fit (fit.trans cap_candidate_vmul_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal16 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate16 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_5" i=b.mem "candidate_vmul_5" i
    rw [ha,hb]
    exact values16 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal16 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate16 rest rows t r i outside

theorem pairedStage16 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsigmoid_backward : 65536 ≤ limits "vsigmoid_backward") (cap_input2 : 1 ≤ limits "input2") (cap_candidate_vsigmoid_backward : 65536 ≤ limits "candidate_vsigmoid_backward") (cap_vmul_5 : 65536 ≤ limits "vmul_5") (cap_candidate_vmul_5 : 65536 ≤ limits "candidate_vmul_5") (same0 : ∀ off, off < 65536 → s.mem "vsigmoid_backward" off = t.mem "candidate_vsigmoid_backward" off) (same1 : ∀ off, off < 1 → s.mem "input2" off = t.mem "input2" off) :
    ∃ a b, StageResult (model rest) limits original16.surfaceBody candidate16.surfaceBody written16 s t a b := by
  simpa only [widthOriginal16_exact,widthCandidate16_exact,written16] using
    pairedAt16 rest limits s t 65536 (Nat.le_refl _) cap_vsigmoid_backward cap_input2 cap_candidate_vsigmoid_backward cap_vmul_5 cap_candidate_vmul_5 same0 same1

#axiomsClean pairedAt16

#axiomsClean pairedStage16
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
