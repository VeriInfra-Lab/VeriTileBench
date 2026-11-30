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

def widthOriginal6 (rows : Nat) : ComputeKernel :=
  let vmul_4_ptr : RegionName := "vmul_4"
  let vadd_1_ptr : RegionName := "vadd_1"
  triton {
    r6_z = tl.arange($(rows))
    r6_value = (tl.load($(vmul_4_ptr) + r6_z, dtype=tl.float32) + 1.0)
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(rows)])
    tl.store($(vadd_1_ptr) + r6_z, r6_value)
  }

theorem widthOriginal6_exact : widthOriginal6 256=original6 := rfl

def runOriginal6 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal6 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal6 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vmul_4") (fit : rows≤256) (out : rows≤b "vadd_1") :
    Safety.traceSafeList (model rest) b (widthOriginal6 rows).surfaceBody s := by
  simp [widthOriginal6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_1" ∨ rows ≤ i) :
    (runOriginal6 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal6]
  exact DenseRoundtrip.dense_frame rows "vadd_1" _ _ r i outside

#axiomsClean safeOriginal6
#axiomsClean frameOriginal6

def widthCandidate6 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  triton {
    r6_z = tl.arange($(rows))
    r6_value = (tl.load($(candidate_vmul_4_ptr) + r6_z, dtype=tl.float32) + 1.0)
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(rows)])
    tl.store($(candidate_vadd_1_ptr) + r6_z, r6_value)
  }

theorem widthCandidate6_exact : widthCandidate6 256=candidate6 := rfl

def runCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate6 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "candidate_vmul_4") (fit : rows≤256) (out : rows≤b "candidate_vadd_1") :
    Safety.traceSafeList (model rest) b (widthCandidate6 rows).surfaceBody s := by
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_1" ∨ rows ≤ i) :
    (runCandidate6 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate6]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_1" _ _ r i outside

#axiomsClean safeCandidate6
#axiomsClean frameCandidate6

theorem values6 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<256 → s.mem "vmul_4" off=t.mem "candidate_vmul_4" off)
    (j : Fin rows) :
    (runOriginal6 rest rows s).val.mem "vadd_1" j.val =
      (runCandidate6 rest rows t).val.mem "candidate_vadd_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal6,runCandidate6]
  rw [PointwiseScratch.dense_at rows "vadd_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values6

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written6 : RegionPair := ⟨"vadd_1","candidate_vadd_1",256⟩

attribute [local irreducible] runOriginal6 runCandidate6 in
theorem pairedAt6 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vmul_4 : 256 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 256 ≤ limits "candidate_vmul_4") (cap_vadd_1 : 256 ≤ limits "vadd_1") (cap_candidate_vadd_1 : 256 ≤ limits "candidate_vadd_1") (same0 : ∀ off, off < 256 → s.mem "vmul_4" off = t.mem "candidate_vmul_4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal6 rows).surfaceBody (widthCandidate6 rows).surfaceBody
      ⟨"vadd_1","candidate_vadd_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal6 rest rows s limits cap_vmul_4 fit (fit.trans cap_vadd_1)
  have rightSafe := safeCandidate6 rest rows t limits cap_candidate_vmul_4 fit (fit.trans cap_candidate_vadd_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal6 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate6 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_1" i=b.mem "candidate_vadd_1" i
    rw [ha,hb]
    exact values6 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal6 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate6 rest rows t r i outside

theorem pairedStage6 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_4 : 256 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 256 ≤ limits "candidate_vmul_4") (cap_vadd_1 : 256 ≤ limits "vadd_1") (cap_candidate_vadd_1 : 256 ≤ limits "candidate_vadd_1") (same0 : ∀ off, off < 256 → s.mem "vmul_4" off = t.mem "candidate_vmul_4" off) :
    ∃ a b, StageResult (model rest) limits original6.surfaceBody candidate6.surfaceBody written6 s t a b := by
  simpa only [widthOriginal6_exact,widthCandidate6_exact,written6] using
    pairedAt6 rest limits s t 256 (Nat.le_refl _) cap_vmul_4 cap_candidate_vmul_4 cap_vadd_1 cap_candidate_vadd_1 same0

#axiomsClean pairedAt6

#axiomsClean pairedStage6
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
