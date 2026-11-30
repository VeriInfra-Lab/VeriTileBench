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

def widthOriginal134 (rows : Nat) : ComputeKernel :=
  let vrsqrt_1_ptr : RegionName := "vrsqrt_1"
  let vpow_3_ptr : RegionName := "vpow_3"
  triton {
    r134_z = tl.arange($(rows))
    r134_value = ((tl.load($(vrsqrt_1_ptr) + ((((r134_z / $(128)) % $(2)) * $(128)) + (r134_z % $(128))), dtype=tl.float32)) * (tl.load($(vrsqrt_1_ptr) + ((((r134_z / $(128)) % $(2)) * $(128)) + (r134_z % $(128))), dtype=tl.float32)) * (tl.load($(vrsqrt_1_ptr) + ((((r134_z / $(128)) % $(2)) * $(128)) + (r134_z % $(128))), dtype=tl.float32)))
    r134_value = r134_value.to(tl.float32)
    r134_value = tl.broadcast_to(r134_value, [$(rows)])
    tl.store($(vpow_3_ptr) + r134_z, r134_value)
  }

theorem widthOriginal134_exact : widthOriginal134 256=original134 := rfl

def runOriginal134 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal134 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal134,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal134 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vrsqrt_1") (fit : rows≤256) (out : rows≤b "vpow_3") :
    Safety.traceSafeList (model rest) b (widthOriginal134 rows).surfaceBody s := by
  simp [widthOriginal134,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal134 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vpow_3" ∨ rows ≤ i) :
    (runOriginal134 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal134]
  exact DenseRoundtrip.dense_frame rows "vpow_3" _ _ r i outside

#axiomsClean safeOriginal134
#axiomsClean frameOriginal134

def widthCandidate134 (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_1_ptr : RegionName := "candidate_vrsqrt_1"
  let candidate_vpow_3_ptr : RegionName := "candidate_vpow_3"
  triton {
    r134_z = tl.arange($(rows))
    r134_value = ((tl.load($(candidate_vrsqrt_1_ptr) + ((((r134_z / $(128)) % $(2)) * $(128)) + (r134_z % $(128))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_1_ptr) + ((((r134_z / $(128)) % $(2)) * $(128)) + (r134_z % $(128))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_1_ptr) + ((((r134_z / $(128)) % $(2)) * $(128)) + (r134_z % $(128))), dtype=tl.float32)))
    r134_value = r134_value.to(tl.float32)
    r134_value = tl.broadcast_to(r134_value, [$(rows)])
    tl.store($(candidate_vpow_3_ptr) + r134_z, r134_value)
  }

theorem widthCandidate134_exact : widthCandidate134 256=candidate134 := rfl

def runCandidate134 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate134 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate134,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate134 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "candidate_vrsqrt_1") (fit : rows≤256) (out : rows≤b "candidate_vpow_3") :
    Safety.traceSafeList (model rest) b (widthCandidate134 rows).surfaceBody s := by
  simp [widthCandidate134,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate134 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vpow_3" ∨ rows ≤ i) :
    (runCandidate134 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate134]
  exact DenseRoundtrip.dense_frame rows "candidate_vpow_3" _ _ r i outside

#axiomsClean safeCandidate134
#axiomsClean frameCandidate134

theorem values134 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<256 → s.mem "vrsqrt_1" off=t.mem "candidate_vrsqrt_1" off)
    (j : Fin rows) :
    (runOriginal134 rest rows s).val.mem "vpow_3" j.val =
      (runCandidate134 rest rows t).val.mem "candidate_vpow_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal134,runCandidate134]
  rw [PointwiseScratch.dense_at rows "vpow_3" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vpow_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values134

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written134 : RegionPair := ⟨"vpow_3","candidate_vpow_3",256⟩

attribute [local irreducible] runOriginal134 runCandidate134 in
theorem pairedAt134 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vrsqrt_1 : 256 ≤ limits "vrsqrt_1") (cap_candidate_vrsqrt_1 : 256 ≤ limits "candidate_vrsqrt_1") (cap_vpow_3 : 256 ≤ limits "vpow_3") (cap_candidate_vpow_3 : 256 ≤ limits "candidate_vpow_3") (same0 : ∀ off, off < 256 → s.mem "vrsqrt_1" off = t.mem "candidate_vrsqrt_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal134 rows).surfaceBody (widthCandidate134 rows).surfaceBody
      ⟨"vpow_3","candidate_vpow_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal134 rest rows s limits cap_vrsqrt_1 fit (fit.trans cap_vpow_3)
  have rightSafe := safeCandidate134 rest rows t limits cap_candidate_vrsqrt_1 fit (fit.trans cap_candidate_vpow_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal134 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate134 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vpow_3" i=b.mem "candidate_vpow_3" i
    rw [ha,hb]
    exact values134 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal134 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate134 rest rows t r i outside

theorem pairedStage134 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vrsqrt_1 : 256 ≤ limits "vrsqrt_1") (cap_candidate_vrsqrt_1 : 256 ≤ limits "candidate_vrsqrt_1") (cap_vpow_3 : 256 ≤ limits "vpow_3") (cap_candidate_vpow_3 : 256 ≤ limits "candidate_vpow_3") (same0 : ∀ off, off < 256 → s.mem "vrsqrt_1" off = t.mem "candidate_vrsqrt_1" off) :
    ∃ a b, StageResult (model rest) limits original134.surfaceBody candidate134.surfaceBody written134 s t a b := by
  simpa only [widthOriginal134_exact,widthCandidate134_exact,written134] using
    pairedAt134 rest limits s t 256 (Nat.le_refl _) cap_vrsqrt_1 cap_candidate_vrsqrt_1 cap_vpow_3 cap_candidate_vpow_3 same0

#axiomsClean pairedAt134

#axiomsClean pairedStage134
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
