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

def widthOriginal7 (rows : Nat) : ComputeKernel :=
  let parameter5_ptr : RegionName := "parameter5"
  let vmul_5_ptr : RegionName := "vmul_5"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = (tl.load($(parameter5_ptr) + ((((r7_z / $(256)) % $(2048)) * $(256)) + (r7_z % $(256))), dtype=tl.float32) * 0.0625)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(vmul_5_ptr) + r7_z, r7_value)
  }

theorem widthOriginal7_exact : widthOriginal7 524288=original7 := rfl

def runOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 524288≤b "parameter5") (fit : rows≤524288) (out : rows≤b "vmul_5") :
    Safety.traceSafeList (model rest) b (widthOriginal7 rows).surfaceBody s := by
  simp [widthOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_5" ∨ rows ≤ i) :
    (runOriginal7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal7]
  exact DenseRoundtrip.dense_frame rows "vmul_5" _ _ r i outside

#axiomsClean safeOriginal7
#axiomsClean frameOriginal7

def widthCandidate7 (rows : Nat) : ComputeKernel :=
  let parameter5_ptr : RegionName := "parameter5"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  triton {
    r7_z = tl.arange($(rows))
    r7_value = (tl.load($(parameter5_ptr) + ((((r7_z / $(256)) % $(2048)) * $(256)) + (r7_z % $(256))), dtype=tl.float32) * 0.0625)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(rows)])
    tl.store($(candidate_vmul_5_ptr) + r7_z, r7_value)
  }

theorem widthCandidate7_exact : widthCandidate7 524288=candidate7 := rfl

def runCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate7 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 524288≤b "parameter5") (fit : rows≤524288) (out : rows≤b "candidate_vmul_5") :
    Safety.traceSafeList (model rest) b (widthCandidate7 rows).surfaceBody s := by
  simp [widthCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_5" ∨ rows ≤ i) :
    (runCandidate7 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate7]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_5" _ _ r i outside

#axiomsClean safeCandidate7
#axiomsClean frameCandidate7

theorem values7 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤524288)
    (same0 : ∀ off, off<524288 → s.mem "parameter5" off=t.mem "parameter5" off)
    (j : Fin rows) :
    (runOriginal7 rest rows s).val.mem "vmul_5" j.val =
      (runCandidate7 rest rows t).val.mem "candidate_vmul_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal7,runCandidate7]
  rw [PointwiseScratch.dense_at rows "vmul_5" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values7

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written7 : RegionPair := ⟨"vmul_5","candidate_vmul_5",524288⟩

attribute [local irreducible] runOriginal7 runCandidate7 in
theorem pairedAt7 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 524288) (cap_parameter5 : 524288 ≤ limits "parameter5") (cap_vmul_5 : 524288 ≤ limits "vmul_5") (cap_candidate_vmul_5 : 524288 ≤ limits "candidate_vmul_5") (same0 : ∀ off, off < 524288 → s.mem "parameter5" off = t.mem "parameter5" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal7 rows).surfaceBody (widthCandidate7 rows).surfaceBody
      ⟨"vmul_5","candidate_vmul_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal7 rest rows s limits cap_parameter5 fit (fit.trans cap_vmul_5)
  have rightSafe := safeCandidate7 rest rows t limits cap_parameter5 fit (fit.trans cap_candidate_vmul_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal7 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate7 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_5" i=b.mem "candidate_vmul_5" i
    rw [ha,hb]
    exact values7 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal7 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate7 rest rows t r i outside

theorem pairedStage7 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter5 : 524288 ≤ limits "parameter5") (cap_vmul_5 : 524288 ≤ limits "vmul_5") (cap_candidate_vmul_5 : 524288 ≤ limits "candidate_vmul_5") (same0 : ∀ off, off < 524288 → s.mem "parameter5" off = t.mem "parameter5" off) :
    ∃ a b, StageResult (model rest) limits original7.surfaceBody candidate7.surfaceBody written7 s t a b := by
  simpa only [widthOriginal7_exact,widthCandidate7_exact,written7] using
    pairedAt7 rest limits s t 524288 (Nat.le_refl _) cap_parameter5 cap_vmul_5 cap_candidate_vmul_5 same0

#axiomsClean pairedAt7

#axiomsClean pairedStage7
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
