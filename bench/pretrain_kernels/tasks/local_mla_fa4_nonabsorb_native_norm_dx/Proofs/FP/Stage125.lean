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

def widthOriginal125 (rows : Nat) : ComputeKernel :=
  let vadd_14_ptr : RegionName := "vadd_14"
  let vslice_backward_8_ptr : RegionName := "vslice_backward_8"
  triton {
    r125_z = tl.arange($(rows))
    r125_value = tl.where((((r125_z % $(64)) >= $(1)) & ((r125_z % $(64)) < $(64)) & (((r125_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(vadd_14_ptr) + ((((r125_z / $(65536)) % $(2)) * $(32768)) + (((r125_z / $(8192)) % $(8)) * $(4096)) + (((r125_z / $(64)) % $(128)) * $(32)) + ((((r125_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r125_value = r125_value.to(tl.bfloat16)
    r125_value = tl.broadcast_to(r125_value, [$(rows)])
    tl.store($(vslice_backward_8_ptr) + r125_z, r125_value)
  }

theorem widthOriginal125_exact : widthOriginal125 131072=original125 := rfl

def runOriginal125 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal125 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal125,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal125 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vadd_14") (fit : rows≤131072) (out : rows≤b "vslice_backward_8") :
    Safety.traceSafeList (model rest) b (widthOriginal125 rows).surfaceBody s := by
  simp [widthOriginal125,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal125 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_8" ∨ rows ≤ i) :
    (runOriginal125 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal125]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_8" _ _ r i outside

#axiomsClean safeOriginal125
#axiomsClean frameOriginal125

def widthCandidate125 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_14_ptr : RegionName := "candidate_vadd_14"
  let candidate_vslice_backward_8_ptr : RegionName := "candidate_vslice_backward_8"
  triton {
    r125_z = tl.arange($(rows))
    r125_value = tl.where((((r125_z % $(64)) >= $(1)) & ((r125_z % $(64)) < $(64)) & (((r125_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vadd_14_ptr) + ((((r125_z / $(65536)) % $(2)) * $(32768)) + (((r125_z / $(8192)) % $(8)) * $(4096)) + (((r125_z / $(64)) % $(128)) * $(32)) + ((((r125_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r125_value = r125_value.to(tl.bfloat16)
    r125_value = tl.broadcast_to(r125_value, [$(rows)])
    tl.store($(candidate_vslice_backward_8_ptr) + r125_z, r125_value)
  }

theorem widthCandidate125_exact : widthCandidate125 131072=candidate125 := rfl

def runCandidate125 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate125 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate125,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate125 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vadd_14") (fit : rows≤131072) (out : rows≤b "candidate_vslice_backward_8") :
    Safety.traceSafeList (model rest) b (widthCandidate125 rows).surfaceBody s := by
  simp [widthCandidate125,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate125 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_8" ∨ rows ≤ i) :
    (runCandidate125 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate125]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_8" _ _ r i outside

#axiomsClean safeCandidate125
#axiomsClean frameCandidate125

theorem values125 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<65536 → s.mem "vadd_14" off=t.mem "candidate_vadd_14" off)
    (j : Fin rows) :
    (runOriginal125 rest rows s).val.mem "vslice_backward_8" j.val =
      (runCandidate125 rest rows t).val.mem "candidate_vslice_backward_8" j.val := by
  have inside := j.isLt
  simp only [runOriginal125,runCandidate125]
  rw [PointwiseScratch.dense_at rows "vslice_backward_8" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_8" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values125

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written125 : RegionPair := ⟨"vslice_backward_8","candidate_vslice_backward_8",131072⟩

attribute [local irreducible] runOriginal125 runCandidate125 in
theorem pairedAt125 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vadd_14 : 65536 ≤ limits "vadd_14") (cap_candidate_vadd_14 : 65536 ≤ limits "candidate_vadd_14") (cap_vslice_backward_8 : 131072 ≤ limits "vslice_backward_8") (cap_candidate_vslice_backward_8 : 131072 ≤ limits "candidate_vslice_backward_8") (same0 : ∀ off, off < 65536 → s.mem "vadd_14" off = t.mem "candidate_vadd_14" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal125 rows).surfaceBody (widthCandidate125 rows).surfaceBody
      ⟨"vslice_backward_8","candidate_vslice_backward_8",rows⟩ s t a b := by
  have leftSafe := safeOriginal125 rest rows s limits cap_vadd_14 fit (fit.trans cap_vslice_backward_8)
  have rightSafe := safeCandidate125 rest rows t limits cap_candidate_vadd_14 fit (fit.trans cap_candidate_vslice_backward_8)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal125 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate125 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_8" i=b.mem "candidate_vslice_backward_8" i
    rw [ha,hb]
    exact values125 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal125 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate125 rest rows t r i outside

theorem pairedStage125 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_14 : 65536 ≤ limits "vadd_14") (cap_candidate_vadd_14 : 65536 ≤ limits "candidate_vadd_14") (cap_vslice_backward_8 : 131072 ≤ limits "vslice_backward_8") (cap_candidate_vslice_backward_8 : 131072 ≤ limits "candidate_vslice_backward_8") (same0 : ∀ off, off < 65536 → s.mem "vadd_14" off = t.mem "candidate_vadd_14" off) :
    ∃ a b, StageResult (model rest) limits original125.surfaceBody candidate125.surfaceBody written125 s t a b := by
  simpa only [widthOriginal125_exact,widthCandidate125_exact,written125] using
    pairedAt125 rest limits s t 131072 (Nat.le_refl _) cap_vadd_14 cap_candidate_vadd_14 cap_vslice_backward_8 cap_candidate_vslice_backward_8 same0

#axiomsClean pairedAt125

#axiomsClean pairedStage125
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
