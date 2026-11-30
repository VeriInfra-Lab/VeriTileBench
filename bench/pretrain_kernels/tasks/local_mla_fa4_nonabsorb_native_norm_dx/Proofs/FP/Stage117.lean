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

def widthOriginal117 (rows : Nat) : ComputeKernel :=
  let vadd_10_ptr : RegionName := "vadd_10"
  let vneg_1_ptr : RegionName := "vneg_1"
  triton {
    r117_z = tl.arange($(rows))
    r117_value = -tl.load($(vadd_10_ptr) + ((((r117_z / $(32768)) % $(2)) * $(196608)) + (((r117_z / $(32)) % $(128)) * $(1536)) + (((r117_z / $(4096)) % $(8)) * $(192)) + (r117_z % $(32)) + $(128)), dtype=tl.bfloat16)
    r117_value = r117_value.to(tl.bfloat16)
    r117_value = tl.broadcast_to(r117_value, [$(rows)])
    tl.store($(vneg_1_ptr) + r117_z, r117_value)
  }

theorem widthOriginal117_exact : widthOriginal117 65536=original117 := rfl

def runOriginal117 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal117 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal117,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal117 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vadd_10") (fit : rows≤65536) (out : rows≤b "vneg_1") :
    Safety.traceSafeList (model rest) b (widthOriginal117 rows).surfaceBody s := by
  simp [widthOriginal117,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal117 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vneg_1" ∨ rows ≤ i) :
    (runOriginal117 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal117]
  exact DenseRoundtrip.dense_frame rows "vneg_1" _ _ r i outside

#axiomsClean safeOriginal117
#axiomsClean frameOriginal117

def widthCandidate117 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  triton {
    r117_z = tl.arange($(rows))
    r117_value = -tl.load($(candidate_vadd_10_ptr) + ((((r117_z / $(32768)) % $(2)) * $(196608)) + (((r117_z / $(32)) % $(128)) * $(1536)) + (((r117_z / $(4096)) % $(8)) * $(192)) + (r117_z % $(32)) + $(128)), dtype=tl.bfloat16)
    r117_value = r117_value.to(tl.bfloat16)
    r117_value = tl.broadcast_to(r117_value, [$(rows)])
    tl.store($(candidate_vneg_1_ptr) + r117_z, r117_value)
  }

theorem widthCandidate117_exact : widthCandidate117 65536=candidate117 := rfl

def runCandidate117 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate117 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate117,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate117 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vadd_10") (fit : rows≤65536) (out : rows≤b "candidate_vneg_1") :
    Safety.traceSafeList (model rest) b (widthCandidate117 rows).surfaceBody s := by
  simp [widthCandidate117,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate117 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vneg_1" ∨ rows ≤ i) :
    (runCandidate117 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate117]
  exact DenseRoundtrip.dense_frame rows "candidate_vneg_1" _ _ r i outside

#axiomsClean safeCandidate117
#axiomsClean frameCandidate117

theorem values117 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<393216 → s.mem "vadd_10" off=t.mem "candidate_vadd_10" off)
    (j : Fin rows) :
    (runOriginal117 rest rows s).val.mem "vneg_1" j.val =
      (runCandidate117 rest rows t).val.mem "candidate_vneg_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal117,runCandidate117]
  rw [PointwiseScratch.dense_at rows "vneg_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vneg_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values117

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written117 : RegionPair := ⟨"vneg_1","candidate_vneg_1",65536⟩

attribute [local irreducible] runOriginal117 runCandidate117 in
theorem pairedAt117 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (cap_vneg_1 : 65536 ≤ limits "vneg_1") (cap_candidate_vneg_1 : 65536 ≤ limits "candidate_vneg_1") (same0 : ∀ off, off < 393216 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal117 rows).surfaceBody (widthCandidate117 rows).surfaceBody
      ⟨"vneg_1","candidate_vneg_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal117 rest rows s limits cap_vadd_10 fit (fit.trans cap_vneg_1)
  have rightSafe := safeCandidate117 rest rows t limits cap_candidate_vadd_10 fit (fit.trans cap_candidate_vneg_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal117 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate117 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vneg_1" i=b.mem "candidate_vneg_1" i
    rw [ha,hb]
    exact values117 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal117 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate117 rest rows t r i outside

theorem pairedStage117 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_10 : 393216 ≤ limits "vadd_10") (cap_candidate_vadd_10 : 393216 ≤ limits "candidate_vadd_10") (cap_vneg_1 : 65536 ≤ limits "vneg_1") (cap_candidate_vneg_1 : 65536 ≤ limits "candidate_vneg_1") (same0 : ∀ off, off < 393216 → s.mem "vadd_10" off = t.mem "candidate_vadd_10" off) :
    ∃ a b, StageResult (model rest) limits original117.surfaceBody candidate117.surfaceBody written117 s t a b := by
  simpa only [widthOriginal117_exact,widthCandidate117_exact,written117] using
    pairedAt117 rest limits s t 65536 (Nat.le_refl _) cap_vadd_10 cap_candidate_vadd_10 cap_vneg_1 cap_candidate_vneg_1 same0

#axiomsClean pairedAt117

#axiomsClean pairedStage117
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
