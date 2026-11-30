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

def widthOriginal18 (rows : Nat) : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vsigmoid_backward_ptr : RegionName := "vsigmoid_backward"
  let vmul_7_ptr : RegionName := "vmul_7"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = (tl.load($(vsigmoid_backward_ptr) + ((((r18_z / $(16384)) % $(2)) * $(16384)) + (((r18_z / $(4)) % $(4096)) * $(4)) + (r18_z % $(4))), dtype=tl.float32) * tl.load($(vmul_ptr) + ((((r18_z / $(16384)) % $(2)) * $(32768)) + (((r18_z / $(4)) % $(4096)) * $(8)) + (r18_z % $(4)) + $(4)), dtype=tl.float32))
    r18_value = r18_value.to(tl.float32)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(vmul_7_ptr) + r18_z, r18_value)
  }

theorem widthOriginal18_exact : widthOriginal18 32768=original18 := rfl

def runOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal18 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "vsigmoid_backward") (lower1 : 65536≤b "vmul") (fit : rows≤32768) (out : rows≤b "vmul_7") :
    Safety.traceSafeList (model rest) b (widthOriginal18 rows).surfaceBody s := by
  simp [widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_7" ∨ rows ≤ i) :
    (runOriginal18 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal18]
  exact DenseRoundtrip.dense_frame rows "vmul_7" _ _ r i outside

#axiomsClean safeOriginal18
#axiomsClean frameOriginal18

def widthCandidate18 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vsigmoid_backward_ptr : RegionName := "candidate_vsigmoid_backward"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = (tl.load($(candidate_vsigmoid_backward_ptr) + ((((r18_z / $(16384)) % $(2)) * $(16384)) + (((r18_z / $(4)) % $(4096)) * $(4)) + (r18_z % $(4))), dtype=tl.float32) * tl.load($(candidate_vmul_ptr) + ((((r18_z / $(16384)) % $(2)) * $(32768)) + (((r18_z / $(4)) % $(4096)) * $(8)) + (r18_z % $(4)) + $(4)), dtype=tl.float32))
    r18_value = r18_value.to(tl.float32)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(candidate_vmul_7_ptr) + r18_z, r18_value)
  }

theorem widthCandidate18_exact : widthCandidate18 32768=candidate18 := rfl

def runCandidate18 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate18 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate18 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "candidate_vsigmoid_backward") (lower1 : 65536≤b "candidate_vmul") (fit : rows≤32768) (out : rows≤b "candidate_vmul_7") :
    Safety.traceSafeList (model rest) b (widthCandidate18 rows).surfaceBody s := by
  simp [widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate18 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_7" ∨ rows ≤ i) :
    (runCandidate18 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate18]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_7" _ _ r i outside

#axiomsClean safeCandidate18
#axiomsClean frameCandidate18

theorem values18 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤32768)
    (same0 : ∀ off, off<32768 → s.mem "vsigmoid_backward" off=t.mem "candidate_vsigmoid_backward" off) (same1 : ∀ off, off<65536 → s.mem "vmul" off=t.mem "candidate_vmul" off)
    (j : Fin rows) :
    (runOriginal18 rest rows s).val.mem "vmul_7" j.val =
      (runCandidate18 rest rows t).val.mem "candidate_vmul_7" j.val := by
  have inside := j.isLt
  simp only [runOriginal18,runCandidate18]
  rw [PointwiseScratch.dense_at rows "vmul_7" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_7" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values18

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written18 : RegionPair := ⟨"vmul_7","candidate_vmul_7",32768⟩

attribute [local irreducible] runOriginal18 runCandidate18 in
theorem pairedAt18 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32768) (cap_vsigmoid_backward : 32768 ≤ limits "vsigmoid_backward") (cap_vmul : 65536 ≤ limits "vmul") (cap_candidate_vsigmoid_backward : 32768 ≤ limits "candidate_vsigmoid_backward") (cap_candidate_vmul : 65536 ≤ limits "candidate_vmul") (cap_vmul_7 : 32768 ≤ limits "vmul_7") (cap_candidate_vmul_7 : 32768 ≤ limits "candidate_vmul_7") (same0 : ∀ off, off < 32768 → s.mem "vsigmoid_backward" off = t.mem "candidate_vsigmoid_backward" off) (same1 : ∀ off, off < 65536 → s.mem "vmul" off = t.mem "candidate_vmul" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal18 rows).surfaceBody (widthCandidate18 rows).surfaceBody
      ⟨"vmul_7","candidate_vmul_7",rows⟩ s t a b := by
  have leftSafe := safeOriginal18 rest rows s limits cap_vsigmoid_backward cap_vmul fit (fit.trans cap_vmul_7)
  have rightSafe := safeCandidate18 rest rows t limits cap_candidate_vsigmoid_backward cap_candidate_vmul fit (fit.trans cap_candidate_vmul_7)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal18 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate18 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_7" i=b.mem "candidate_vmul_7" i
    rw [ha,hb]
    exact values18 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal18 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate18 rest rows t r i outside

theorem pairedStage18 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsigmoid_backward : 32768 ≤ limits "vsigmoid_backward") (cap_vmul : 65536 ≤ limits "vmul") (cap_candidate_vsigmoid_backward : 32768 ≤ limits "candidate_vsigmoid_backward") (cap_candidate_vmul : 65536 ≤ limits "candidate_vmul") (cap_vmul_7 : 32768 ≤ limits "vmul_7") (cap_candidate_vmul_7 : 32768 ≤ limits "candidate_vmul_7") (same0 : ∀ off, off < 32768 → s.mem "vsigmoid_backward" off = t.mem "candidate_vsigmoid_backward" off) (same1 : ∀ off, off < 65536 → s.mem "vmul" off = t.mem "candidate_vmul" off) :
    ∃ a b, StageResult (model rest) limits original18.surfaceBody candidate18.surfaceBody written18 s t a b := by
  simpa only [widthOriginal18_exact,widthCandidate18_exact,written18] using
    pairedAt18 rest limits s t 32768 (Nat.le_refl _) cap_vsigmoid_backward cap_vmul cap_candidate_vsigmoid_backward cap_candidate_vmul cap_vmul_7 cap_candidate_vmul_7 same0 same1

#axiomsClean pairedAt18

#axiomsClean pairedStage18
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDscale
