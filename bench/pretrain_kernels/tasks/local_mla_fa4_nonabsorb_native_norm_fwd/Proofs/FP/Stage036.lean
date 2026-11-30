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
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal36 (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vmul_12_ptr : RegionName := "vmul_12"
  triton {
    r36_z = tl.arange($(rows))
    r36_value = (tl.load($(vmm_1_ptr) + ((((r36_z / $(32768)) % $(2)) * $(196608)) + (((r36_z / $(32)) % $(128)) * $(1536)) + (((r36_z / $(4096)) % $(8)) * $(192)) + ((r36_z % $(32)) * $(2)) + $(129)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r36_value = r36_value.to(tl.bfloat16)
    r36_value = tl.broadcast_to(r36_value, [$(rows)])
    tl.store($(vmul_12_ptr) + r36_z, r36_value)
  }

theorem widthOriginal36_exact : widthOriginal36 65536=original36 := rfl

def runOriginal36 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal36 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal36 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vmm_1") (fit : rows≤65536) (out : rows≤b "vmul_12") :
    Safety.traceSafeList (model rest) b (widthOriginal36 rows).surfaceBody s := by
  simp [widthOriginal36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal36 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_12" ∨ rows ≤ i) :
    (runOriginal36 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal36]
  exact DenseRoundtrip.dense_frame rows "vmul_12" _ _ r i outside

#axiomsClean safeOriginal36
#axiomsClean frameOriginal36

def widthCandidate36 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vmul_12_ptr : RegionName := "candidate_vmul_12"
  triton {
    r36_z = tl.arange($(rows))
    r36_value = (tl.load($(candidate_vmm_1_ptr) + ((((r36_z / $(32768)) % $(2)) * $(196608)) + (((r36_z / $(32)) % $(128)) * $(1536)) + (((r36_z / $(4096)) % $(8)) * $(192)) + ((r36_z % $(32)) * $(2)) + $(129)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r36_value = r36_value.to(tl.bfloat16)
    r36_value = tl.broadcast_to(r36_value, [$(rows)])
    tl.store($(candidate_vmul_12_ptr) + r36_z, r36_value)
  }

theorem widthCandidate36_exact : widthCandidate36 65536=candidate36 := rfl

def runCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate36 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vmm_1") (fit : rows≤65536) (out : rows≤b "candidate_vmul_12") :
    Safety.traceSafeList (model rest) b (widthCandidate36 rows).surfaceBody s := by
  simp [widthCandidate36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate36 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_12" ∨ rows ≤ i) :
    (runCandidate36 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate36]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_12" _ _ r i outside

#axiomsClean safeCandidate36
#axiomsClean frameCandidate36

theorem values36 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<393216 → s.mem "vmm_1" off=t.mem "candidate_vmm_1" off)
    (j : Fin rows) :
    (runOriginal36 rest rows s).val.mem "vmul_12" j.val =
      (runCandidate36 rest rows t).val.mem "candidate_vmul_12" j.val := by
  have inside := j.isLt
  simp only [runOriginal36,runCandidate36]
  rw [PointwiseScratch.dense_at rows "vmul_12" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_12" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values36

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written36 : RegionPair := ⟨"vmul_12","candidate_vmul_12",65536⟩

attribute [local irreducible] runOriginal36 runCandidate36 in
theorem pairedAt36 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmm_1 : 393216 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 393216 ≤ limits "candidate_vmm_1") (cap_vmul_12 : 65536 ≤ limits "vmul_12") (cap_candidate_vmul_12 : 65536 ≤ limits "candidate_vmul_12") (same0 : ∀ off, off < 393216 → s.mem "vmm_1" off = t.mem "candidate_vmm_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal36 rows).surfaceBody (widthCandidate36 rows).surfaceBody
      ⟨"vmul_12","candidate_vmul_12",rows⟩ s t a b := by
  have leftSafe := safeOriginal36 rest rows s limits cap_vmm_1 fit (fit.trans cap_vmul_12)
  have rightSafe := safeCandidate36 rest rows t limits cap_candidate_vmm_1 fit (fit.trans cap_candidate_vmul_12)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal36 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate36 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_12" i=b.mem "candidate_vmul_12" i
    rw [ha,hb]
    exact values36 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal36 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate36 rest rows t r i outside

theorem pairedStage36 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_1 : 393216 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 393216 ≤ limits "candidate_vmm_1") (cap_vmul_12 : 65536 ≤ limits "vmul_12") (cap_candidate_vmul_12 : 65536 ≤ limits "candidate_vmul_12") (same0 : ∀ off, off < 393216 → s.mem "vmm_1" off = t.mem "candidate_vmm_1" off) :
    ∃ a b, StageResult (model rest) limits original36.surfaceBody candidate36.surfaceBody written36 s t a b := by
  simpa only [widthOriginal36_exact,widthCandidate36_exact,written36] using
    pairedAt36 rest limits s t 65536 (Nat.le_refl _) cap_vmm_1 cap_candidate_vmm_1 cap_vmul_12 cap_candidate_vmul_12 same0

#axiomsClean pairedAt36

#axiomsClean pairedStage36
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
