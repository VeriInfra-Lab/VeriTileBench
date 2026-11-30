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

def widthOriginal85 (rows : Nat) : ComputeKernel :=
  let vbmm_9_ptr : RegionName := "vbmm_9"
  let vto_copy_28_ptr : RegionName := "vto_copy_28"
  triton {
    r85_z = tl.arange($(rows))
    r85_value = tl.load($(vbmm_9_ptr) + ((((r85_z / $(24576)) % $(8)) * $(24576)) + (((r85_z / $(192)) % $(128)) * $(192)) + (r85_z % $(192))), dtype=tl.float32)
    r85_value = r85_value.to(tl.bfloat16)
    r85_value = tl.broadcast_to(r85_value, [$(rows)])
    tl.store($(vto_copy_28_ptr) + r85_z, r85_value)
  }

theorem widthOriginal85_exact : widthOriginal85 196608=original85 := rfl

def runOriginal85 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal85 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal85,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal85 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "vbmm_9") (fit : rows≤196608) (out : rows≤b "vto_copy_28") :
    Safety.traceSafeList (model rest) b (widthOriginal85 rows).surfaceBody s := by
  simp [widthOriginal85,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal85 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_28" ∨ rows ≤ i) :
    (runOriginal85 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal85]
  exact DenseRoundtrip.dense_frame rows "vto_copy_28" _ _ r i outside

#axiomsClean safeOriginal85
#axiomsClean frameOriginal85

def widthCandidate85 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_9_ptr : RegionName := "candidate_vbmm_9"
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  triton {
    r85_z = tl.arange($(rows))
    r85_value = tl.load($(candidate_vbmm_9_ptr) + ((((r85_z / $(24576)) % $(8)) * $(24576)) + (((r85_z / $(192)) % $(128)) * $(192)) + (r85_z % $(192))), dtype=tl.float32)
    r85_value = r85_value.to(tl.bfloat16)
    r85_value = tl.broadcast_to(r85_value, [$(rows)])
    tl.store($(candidate_vto_copy_28_ptr) + r85_z, r85_value)
  }

theorem widthCandidate85_exact : widthCandidate85 196608=candidate85 := rfl

def runCandidate85 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate85 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate85,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate85 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "candidate_vbmm_9") (fit : rows≤196608) (out : rows≤b "candidate_vto_copy_28") :
    Safety.traceSafeList (model rest) b (widthCandidate85 rows).surfaceBody s := by
  simp [widthCandidate85,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate85 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_28" ∨ rows ≤ i) :
    (runCandidate85 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate85]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_28" _ _ r i outside

#axiomsClean safeCandidate85
#axiomsClean frameCandidate85

theorem values85 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤196608)
    (same0 : ∀ off, off<196608 → s.mem "vbmm_9" off=t.mem "candidate_vbmm_9" off)
    (j : Fin rows) :
    (runOriginal85 rest rows s).val.mem "vto_copy_28" j.val =
      (runCandidate85 rest rows t).val.mem "candidate_vto_copy_28" j.val := by
  have inside := j.isLt
  simp only [runOriginal85,runCandidate85]
  rw [PointwiseScratch.dense_at rows "vto_copy_28" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_28" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values85

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written85 : RegionPair := ⟨"vto_copy_28","candidate_vto_copy_28",196608⟩

attribute [local irreducible] runOriginal85 runCandidate85 in
theorem pairedAt85 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 196608) (cap_vbmm_9 : 196608 ≤ limits "vbmm_9") (cap_candidate_vbmm_9 : 196608 ≤ limits "candidate_vbmm_9") (cap_vto_copy_28 : 196608 ≤ limits "vto_copy_28") (cap_candidate_vto_copy_28 : 196608 ≤ limits "candidate_vto_copy_28") (same0 : ∀ off, off < 196608 → s.mem "vbmm_9" off = t.mem "candidate_vbmm_9" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal85 rows).surfaceBody (widthCandidate85 rows).surfaceBody
      ⟨"vto_copy_28","candidate_vto_copy_28",rows⟩ s t a b := by
  have leftSafe := safeOriginal85 rest rows s limits cap_vbmm_9 fit (fit.trans cap_vto_copy_28)
  have rightSafe := safeCandidate85 rest rows t limits cap_candidate_vbmm_9 fit (fit.trans cap_candidate_vto_copy_28)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal85 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate85 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_28" i=b.mem "candidate_vto_copy_28" i
    rw [ha,hb]
    exact values85 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal85 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate85 rest rows t r i outside

theorem pairedStage85 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_9 : 196608 ≤ limits "vbmm_9") (cap_candidate_vbmm_9 : 196608 ≤ limits "candidate_vbmm_9") (cap_vto_copy_28 : 196608 ≤ limits "vto_copy_28") (cap_candidate_vto_copy_28 : 196608 ≤ limits "candidate_vto_copy_28") (same0 : ∀ off, off < 196608 → s.mem "vbmm_9" off = t.mem "candidate_vbmm_9" off) :
    ∃ a b, StageResult (model rest) limits original85.surfaceBody candidate85.surfaceBody written85 s t a b := by
  simpa only [widthOriginal85_exact,widthCandidate85_exact,written85] using
    pairedAt85 rest limits s t 196608 (Nat.le_refl _) cap_vbmm_9 cap_candidate_vbmm_9 cap_vto_copy_28 cap_candidate_vto_copy_28 same0

#axiomsClean pairedAt85

#axiomsClean pairedStage85
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
