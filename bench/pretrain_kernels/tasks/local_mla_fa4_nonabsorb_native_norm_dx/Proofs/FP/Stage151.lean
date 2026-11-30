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

def widthOriginal151 (rows : Nat) : ComputeKernel :=
  let vrsqrt_ptr : RegionName := "vrsqrt"
  let vpow_5_ptr : RegionName := "vpow_5"
  triton {
    r151_z = tl.arange($(rows))
    r151_value = ((tl.load($(vrsqrt_ptr) + ((((r151_z / $(128)) % $(2)) * $(128)) + (r151_z % $(128))), dtype=tl.float32)) * (tl.load($(vrsqrt_ptr) + ((((r151_z / $(128)) % $(2)) * $(128)) + (r151_z % $(128))), dtype=tl.float32)) * (tl.load($(vrsqrt_ptr) + ((((r151_z / $(128)) % $(2)) * $(128)) + (r151_z % $(128))), dtype=tl.float32)))
    r151_value = r151_value.to(tl.float32)
    r151_value = tl.broadcast_to(r151_value, [$(rows)])
    tl.store($(vpow_5_ptr) + r151_z, r151_value)
  }

theorem widthOriginal151_exact : widthOriginal151 256=original151 := rfl

def runOriginal151 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal151 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal151,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal151 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vrsqrt") (fit : rows≤256) (out : rows≤b "vpow_5") :
    Safety.traceSafeList (model rest) b (widthOriginal151 rows).surfaceBody s := by
  simp [widthOriginal151,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal151 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vpow_5" ∨ rows ≤ i) :
    (runOriginal151 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal151]
  exact DenseRoundtrip.dense_frame rows "vpow_5" _ _ r i outside

#axiomsClean safeOriginal151
#axiomsClean frameOriginal151

def widthCandidate151 (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  let candidate_vpow_5_ptr : RegionName := "candidate_vpow_5"
  triton {
    r151_z = tl.arange($(rows))
    r151_value = ((tl.load($(candidate_vrsqrt_ptr) + ((((r151_z / $(128)) % $(2)) * $(128)) + (r151_z % $(128))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_ptr) + ((((r151_z / $(128)) % $(2)) * $(128)) + (r151_z % $(128))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_ptr) + ((((r151_z / $(128)) % $(2)) * $(128)) + (r151_z % $(128))), dtype=tl.float32)))
    r151_value = r151_value.to(tl.float32)
    r151_value = tl.broadcast_to(r151_value, [$(rows)])
    tl.store($(candidate_vpow_5_ptr) + r151_z, r151_value)
  }

theorem widthCandidate151_exact : widthCandidate151 256=candidate151 := rfl

def runCandidate151 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate151 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate151,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate151 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "candidate_vrsqrt") (fit : rows≤256) (out : rows≤b "candidate_vpow_5") :
    Safety.traceSafeList (model rest) b (widthCandidate151 rows).surfaceBody s := by
  simp [widthCandidate151,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate151 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vpow_5" ∨ rows ≤ i) :
    (runCandidate151 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate151]
  exact DenseRoundtrip.dense_frame rows "candidate_vpow_5" _ _ r i outside

#axiomsClean safeCandidate151
#axiomsClean frameCandidate151

theorem values151 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<256 → s.mem "vrsqrt" off=t.mem "candidate_vrsqrt" off)
    (j : Fin rows) :
    (runOriginal151 rest rows s).val.mem "vpow_5" j.val =
      (runCandidate151 rest rows t).val.mem "candidate_vpow_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal151,runCandidate151]
  rw [PointwiseScratch.dense_at rows "vpow_5" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vpow_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values151

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written151 : RegionPair := ⟨"vpow_5","candidate_vpow_5",256⟩

attribute [local irreducible] runOriginal151 runCandidate151 in
theorem pairedAt151 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vrsqrt : 256 ≤ limits "vrsqrt") (cap_candidate_vrsqrt : 256 ≤ limits "candidate_vrsqrt") (cap_vpow_5 : 256 ≤ limits "vpow_5") (cap_candidate_vpow_5 : 256 ≤ limits "candidate_vpow_5") (same0 : ∀ off, off < 256 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal151 rows).surfaceBody (widthCandidate151 rows).surfaceBody
      ⟨"vpow_5","candidate_vpow_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal151 rest rows s limits cap_vrsqrt fit (fit.trans cap_vpow_5)
  have rightSafe := safeCandidate151 rest rows t limits cap_candidate_vrsqrt fit (fit.trans cap_candidate_vpow_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal151 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate151 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vpow_5" i=b.mem "candidate_vpow_5" i
    rw [ha,hb]
    exact values151 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal151 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate151 rest rows t r i outside

theorem pairedStage151 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vrsqrt : 256 ≤ limits "vrsqrt") (cap_candidate_vrsqrt : 256 ≤ limits "candidate_vrsqrt") (cap_vpow_5 : 256 ≤ limits "vpow_5") (cap_candidate_vpow_5 : 256 ≤ limits "candidate_vpow_5") (same0 : ∀ off, off < 256 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits original151.surfaceBody candidate151.surfaceBody written151 s t a b := by
  simpa only [widthOriginal151_exact,widthCandidate151_exact,written151] using
    pairedAt151 rest limits s t 256 (Nat.le_refl _) cap_vrsqrt cap_candidate_vrsqrt cap_vpow_5 cap_candidate_vpow_5 same0

#axiomsClean pairedAt151

#axiomsClean pairedStage151
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
