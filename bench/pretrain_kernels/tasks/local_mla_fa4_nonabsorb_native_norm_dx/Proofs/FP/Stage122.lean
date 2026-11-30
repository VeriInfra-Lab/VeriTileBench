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

def widthOriginal122 (rows : Nat) : ComputeKernel :=
  let vadd_12_ptr : RegionName := "vadd_12"
  let vslice_backward_6_ptr : RegionName := "vslice_backward_6"
  triton {
    r122_z = tl.arange($(rows))
    r122_value = tl.where((((r122_z % $(64)) >= $(1)) & ((r122_z % $(64)) < $(64)) & (((r122_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(vadd_12_ptr) + ((((r122_z / $(8192)) % $(2)) * $(4096)) + (((r122_z / $(64)) % $(128)) * $(32)) + ((((r122_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r122_value = r122_value.to(tl.bfloat16)
    r122_value = tl.broadcast_to(r122_value, [$(rows)])
    tl.store($(vslice_backward_6_ptr) + r122_z, r122_value)
  }

theorem widthOriginal122_exact : widthOriginal122 16384=original122 := rfl

def runOriginal122 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal122 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal122,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal122 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vadd_12") (fit : rows≤16384) (out : rows≤b "vslice_backward_6") :
    Safety.traceSafeList (model rest) b (widthOriginal122 rows).surfaceBody s := by
  simp [widthOriginal122,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal122 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_6" ∨ rows ≤ i) :
    (runOriginal122 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal122]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_6" _ _ r i outside

#axiomsClean safeOriginal122
#axiomsClean frameOriginal122

def widthCandidate122 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_12_ptr : RegionName := "candidate_vadd_12"
  let candidate_vslice_backward_6_ptr : RegionName := "candidate_vslice_backward_6"
  triton {
    r122_z = tl.arange($(rows))
    r122_value = tl.where((((r122_z % $(64)) >= $(1)) & ((r122_z % $(64)) < $(64)) & (((r122_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vadd_12_ptr) + ((((r122_z / $(8192)) % $(2)) * $(4096)) + (((r122_z / $(64)) % $(128)) * $(32)) + ((((r122_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r122_value = r122_value.to(tl.bfloat16)
    r122_value = tl.broadcast_to(r122_value, [$(rows)])
    tl.store($(candidate_vslice_backward_6_ptr) + r122_z, r122_value)
  }

theorem widthCandidate122_exact : widthCandidate122 16384=candidate122 := rfl

def runCandidate122 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate122 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate122,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate122 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vadd_12") (fit : rows≤16384) (out : rows≤b "candidate_vslice_backward_6") :
    Safety.traceSafeList (model rest) b (widthCandidate122 rows).surfaceBody s := by
  simp [widthCandidate122,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate122 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_6" ∨ rows ≤ i) :
    (runCandidate122 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate122]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_6" _ _ r i outside

#axiomsClean safeCandidate122
#axiomsClean frameCandidate122

theorem values122 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤16384)
    (same0 : ∀ off, off<8192 → s.mem "vadd_12" off=t.mem "candidate_vadd_12" off)
    (j : Fin rows) :
    (runOriginal122 rest rows s).val.mem "vslice_backward_6" j.val =
      (runCandidate122 rest rows t).val.mem "candidate_vslice_backward_6" j.val := by
  have inside := j.isLt
  simp only [runOriginal122,runCandidate122]
  rw [PointwiseScratch.dense_at rows "vslice_backward_6" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_6" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values122

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written122 : RegionPair := ⟨"vslice_backward_6","candidate_vslice_backward_6",16384⟩

attribute [local irreducible] runOriginal122 runCandidate122 in
theorem pairedAt122 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16384) (cap_vadd_12 : 8192 ≤ limits "vadd_12") (cap_candidate_vadd_12 : 8192 ≤ limits "candidate_vadd_12") (cap_vslice_backward_6 : 16384 ≤ limits "vslice_backward_6") (cap_candidate_vslice_backward_6 : 16384 ≤ limits "candidate_vslice_backward_6") (same0 : ∀ off, off < 8192 → s.mem "vadd_12" off = t.mem "candidate_vadd_12" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal122 rows).surfaceBody (widthCandidate122 rows).surfaceBody
      ⟨"vslice_backward_6","candidate_vslice_backward_6",rows⟩ s t a b := by
  have leftSafe := safeOriginal122 rest rows s limits cap_vadd_12 fit (fit.trans cap_vslice_backward_6)
  have rightSafe := safeCandidate122 rest rows t limits cap_candidate_vadd_12 fit (fit.trans cap_candidate_vslice_backward_6)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal122 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate122 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_6" i=b.mem "candidate_vslice_backward_6" i
    rw [ha,hb]
    exact values122 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal122 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate122 rest rows t r i outside

theorem pairedStage122 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_12 : 8192 ≤ limits "vadd_12") (cap_candidate_vadd_12 : 8192 ≤ limits "candidate_vadd_12") (cap_vslice_backward_6 : 16384 ≤ limits "vslice_backward_6") (cap_candidate_vslice_backward_6 : 16384 ≤ limits "candidate_vslice_backward_6") (same0 : ∀ off, off < 8192 → s.mem "vadd_12" off = t.mem "candidate_vadd_12" off) :
    ∃ a b, StageResult (model rest) limits original122.surfaceBody candidate122.surfaceBody written122 s t a b := by
  simpa only [widthOriginal122_exact,widthCandidate122_exact,written122] using
    pairedAt122 rest limits s t 16384 (Nat.le_refl _) cap_vadd_12 cap_candidate_vadd_12 cap_vslice_backward_6 cap_candidate_vslice_backward_6 same0

#axiomsClean pairedAt122

#axiomsClean pairedStage122
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
