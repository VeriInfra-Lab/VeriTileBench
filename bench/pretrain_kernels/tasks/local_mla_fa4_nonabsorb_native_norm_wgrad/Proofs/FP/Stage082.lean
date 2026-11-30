import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal82 (rows : Nat) : ComputeKernel :=
  let vbmm_8_ptr : RegionName := "vbmm_8"
  let vto_copy_28_ptr : RegionName := "vto_copy_28"
  triton {
    r82_z = tl.arange($(rows))
    r82_value = tl.load($(vbmm_8_ptr) + ((((r82_z / $(24576)) % $(8)) * $(24576)) + ((r82_z % $(192)) * $(128)) + ((r82_z / $(192)) % $(128))), dtype=tl.float32)
    r82_value = r82_value.to(tl.bfloat16)
    r82_value = tl.broadcast_to(r82_value, [$(rows)])
    tl.store($(vto_copy_28_ptr) + r82_z, r82_value)
  }

theorem widthOriginal82_exact : widthOriginal82 196608=original82 := rfl

def runOriginal82 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal82 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal82 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "vbmm_8") (fit : rows≤196608) (out : rows≤b "vto_copy_28") :
    Safety.traceSafeList (model rest) b (widthOriginal82 rows).surfaceBody s := by
  simp [widthOriginal82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal82 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_28" ∨ rows ≤ i) :
    (runOriginal82 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal82]
  exact DenseRoundtrip.dense_frame rows "vto_copy_28" _ _ r i outside

#axiomsClean safeOriginal82
#axiomsClean frameOriginal82

def widthCandidate82 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_8_ptr : RegionName := "candidate_vbmm_8"
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  triton {
    r82_z = tl.arange($(rows))
    r82_value = tl.load($(candidate_vbmm_8_ptr) + ((((r82_z / $(24576)) % $(8)) * $(24576)) + ((r82_z % $(192)) * $(128)) + ((r82_z / $(192)) % $(128))), dtype=tl.float32)
    r82_value = r82_value.to(tl.bfloat16)
    r82_value = tl.broadcast_to(r82_value, [$(rows)])
    tl.store($(candidate_vto_copy_28_ptr) + r82_z, r82_value)
  }

theorem widthCandidate82_exact : widthCandidate82 196608=candidate82 := rfl

def runCandidate82 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate82 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate82 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "candidate_vbmm_8") (fit : rows≤196608) (out : rows≤b "candidate_vto_copy_28") :
    Safety.traceSafeList (model rest) b (widthCandidate82 rows).surfaceBody s := by
  simp [widthCandidate82,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate82 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_28" ∨ rows ≤ i) :
    (runCandidate82 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate82]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_28" _ _ r i outside

#axiomsClean safeCandidate82
#axiomsClean frameCandidate82

theorem values82 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤196608)
    (same0 : ∀ off, off<196608 → s.mem "vbmm_8" off=t.mem "candidate_vbmm_8" off)
    (j : Fin rows) :
    (runOriginal82 rest rows s).val.mem "vto_copy_28" j.val =
      (runCandidate82 rest rows t).val.mem "candidate_vto_copy_28" j.val := by
  have inside := j.isLt
  simp only [runOriginal82,runCandidate82]
  rw [PointwiseScratch.dense_at rows "vto_copy_28" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_28" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values82

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written82 : RegionPair := ⟨"vto_copy_28","candidate_vto_copy_28",196608⟩

attribute [local irreducible] runOriginal82 runCandidate82 in
theorem pairedAt82 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 196608) (cap_vbmm_8 : 196608 ≤ limits "vbmm_8") (cap_candidate_vbmm_8 : 196608 ≤ limits "candidate_vbmm_8") (cap_vto_copy_28 : 196608 ≤ limits "vto_copy_28") (cap_candidate_vto_copy_28 : 196608 ≤ limits "candidate_vto_copy_28") (same0 : ∀ off, off < 196608 → s.mem "vbmm_8" off = t.mem "candidate_vbmm_8" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal82 rows).surfaceBody (widthCandidate82 rows).surfaceBody
      ⟨"vto_copy_28","candidate_vto_copy_28",rows⟩ s t a b := by
  have leftSafe := safeOriginal82 rest rows s limits cap_vbmm_8 fit (fit.trans cap_vto_copy_28)
  have rightSafe := safeCandidate82 rest rows t limits cap_candidate_vbmm_8 fit (fit.trans cap_candidate_vto_copy_28)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal82 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate82 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_28" i=b.mem "candidate_vto_copy_28" i
    rw [ha,hb]
    exact values82 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal82 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate82 rest rows t r i outside

theorem pairedStage82 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_8 : 196608 ≤ limits "vbmm_8") (cap_candidate_vbmm_8 : 196608 ≤ limits "candidate_vbmm_8") (cap_vto_copy_28 : 196608 ≤ limits "vto_copy_28") (cap_candidate_vto_copy_28 : 196608 ≤ limits "candidate_vto_copy_28") (same0 : ∀ off, off < 196608 → s.mem "vbmm_8" off = t.mem "candidate_vbmm_8" off) :
    ∃ a b, StageResult (model rest) limits original82.surfaceBody candidate82.surfaceBody written82 s t a b := by
  simpa only [widthOriginal82_exact,widthCandidate82_exact,written82] using
    pairedAt82 rest limits s t 196608 (Nat.le_refl _) cap_vbmm_8 cap_candidate_vbmm_8 cap_vto_copy_28 cap_candidate_vto_copy_28 same0

#axiomsClean pairedAt82

#axiomsClean pairedStage82
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
