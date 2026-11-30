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

def widthOriginal5 (rows : Nat) : ComputeKernel :=
  let parameter4_ptr : RegionName := "parameter4"
  let vmul_4_ptr : RegionName := "vmul_4"
  triton {
    r5_z = tl.arange($(rows))
    r5_value = (tl.load($(parameter4_ptr) + r5_z, dtype=tl.float32) * 0.1)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(rows)])
    tl.store($(vmul_4_ptr) + r5_z, r5_value)
  }

theorem widthOriginal5_exact : widthOriginal5 256=original5 := rfl

def runOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal5 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "parameter4") (fit : rows≤256) (out : rows≤b "vmul_4") :
    Safety.traceSafeList (model rest) b (widthOriginal5 rows).surfaceBody s := by
  simp [widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_4" ∨ rows ≤ i) :
    (runOriginal5 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal5]
  exact DenseRoundtrip.dense_frame rows "vmul_4" _ _ r i outside

#axiomsClean safeOriginal5
#axiomsClean frameOriginal5

def widthCandidate5 (rows : Nat) : ComputeKernel :=
  let parameter4_ptr : RegionName := "parameter4"
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  triton {
    r5_z = tl.arange($(rows))
    r5_value = (tl.load($(parameter4_ptr) + r5_z, dtype=tl.float32) * 0.1)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(rows)])
    tl.store($(candidate_vmul_4_ptr) + r5_z, r5_value)
  }

theorem widthCandidate5_exact : widthCandidate5 256=candidate5 := rfl

def runCandidate5 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate5 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate5 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "parameter4") (fit : rows≤256) (out : rows≤b "candidate_vmul_4") :
    Safety.traceSafeList (model rest) b (widthCandidate5 rows).surfaceBody s := by
  simp [widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate5 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_4" ∨ rows ≤ i) :
    (runCandidate5 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate5]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_4" _ _ r i outside

#axiomsClean safeCandidate5
#axiomsClean frameCandidate5

theorem values5 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<256 → s.mem "parameter4" off=t.mem "parameter4" off)
    (j : Fin rows) :
    (runOriginal5 rest rows s).val.mem "vmul_4" j.val =
      (runCandidate5 rest rows t).val.mem "candidate_vmul_4" j.val := by
  have inside := j.isLt
  simp only [runOriginal5,runCandidate5]
  rw [PointwiseScratch.dense_at rows "vmul_4" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_4" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values5

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written5 : RegionPair := ⟨"vmul_4","candidate_vmul_4",256⟩

attribute [local irreducible] runOriginal5 runCandidate5 in
theorem pairedAt5 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_parameter4 : 256 ≤ limits "parameter4") (cap_vmul_4 : 256 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 256 ≤ limits "candidate_vmul_4") (same0 : ∀ off, off < 256 → s.mem "parameter4" off = t.mem "parameter4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal5 rows).surfaceBody (widthCandidate5 rows).surfaceBody
      ⟨"vmul_4","candidate_vmul_4",rows⟩ s t a b := by
  have leftSafe := safeOriginal5 rest rows s limits cap_parameter4 fit (fit.trans cap_vmul_4)
  have rightSafe := safeCandidate5 rest rows t limits cap_parameter4 fit (fit.trans cap_candidate_vmul_4)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal5 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate5 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_4" i=b.mem "candidate_vmul_4" i
    rw [ha,hb]
    exact values5 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal5 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate5 rest rows t r i outside

theorem pairedStage5 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter4 : 256 ≤ limits "parameter4") (cap_vmul_4 : 256 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 256 ≤ limits "candidate_vmul_4") (same0 : ∀ off, off < 256 → s.mem "parameter4" off = t.mem "parameter4" off) :
    ∃ a b, StageResult (model rest) limits original5.surfaceBody candidate5.surfaceBody written5 s t a b := by
  simpa only [widthOriginal5_exact,widthCandidate5_exact,written5] using
    pairedAt5 rest limits s t 256 (Nat.le_refl _) cap_parameter4 cap_vmul_4 cap_candidate_vmul_4 same0

#axiomsClean pairedAt5

#axiomsClean pairedStage5
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
