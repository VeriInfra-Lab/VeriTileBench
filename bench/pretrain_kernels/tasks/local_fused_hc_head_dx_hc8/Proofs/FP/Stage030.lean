import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal30 (rows : Nat) : ComputeKernel :=
  let vadd_4_ptr : RegionName := "vadd_4"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r30_z = tl.arange($(rows))
    r30_value = tl.load($(vadd_4_ptr) + ((((r30_z / $(67108864)) % $(2)) * $(67108864)) + (((r30_z / $(16384)) % $(4096)) * $(16384)) + (r30_z % $(16384))), dtype=tl.float32)
    r30_value = r30_value.to(tl.bfloat16)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(vto_copy_3_ptr) + r30_z, r30_value)
  }

theorem widthOriginal30_exact : widthOriginal30 134217728=original30 := rfl

def runOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal30 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "vadd_4") (fit : rows≤134217728) (out : rows≤b "vto_copy_3") :
    Safety.traceSafeList (model rest) b (widthOriginal30 rows).surfaceBody s := by
  simp [widthOriginal30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal30 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_3" ∨ rows ≤ i) :
    (runOriginal30 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal30]
  exact DenseRoundtrip.dense_frame rows "vto_copy_3" _ _ r i outside

#axiomsClean safeOriginal30
#axiomsClean frameOriginal30

def widthCandidate30 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_4_ptr : RegionName := "candidate_vadd_4"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r30_z = tl.arange($(rows))
    r30_value = tl.load($(candidate_vadd_4_ptr) + ((((r30_z / $(67108864)) % $(2)) * $(67108864)) + (((r30_z / $(16384)) % $(4096)) * $(16384)) + (r30_z % $(16384))), dtype=tl.float32)
    r30_value = r30_value.to(tl.bfloat16)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(candidate_vto_copy_3_ptr) + r30_z, r30_value)
  }

theorem widthCandidate30_exact : widthCandidate30 134217728=candidate30 := rfl

def runCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate30 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "candidate_vadd_4") (fit : rows≤134217728) (out : rows≤b "candidate_vto_copy_3") :
    Safety.traceSafeList (model rest) b (widthCandidate30 rows).surfaceBody s := by
  simp [widthCandidate30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_3" ∨ rows ≤ i) :
    (runCandidate30 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate30]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_3" _ _ r i outside

#axiomsClean safeCandidate30
#axiomsClean frameCandidate30

theorem values30 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤134217728)
    (same0 : ∀ off, off<134217728 → s.mem "vadd_4" off=t.mem "candidate_vadd_4" off)
    (j : Fin rows) :
    (runOriginal30 rest rows s).val.mem "vto_copy_3" j.val =
      (runCandidate30 rest rows t).val.mem "candidate_vto_copy_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal30,runCandidate30]
  rw [PointwiseScratch.dense_at rows "vto_copy_3" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values30

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written30 : RegionPair := ⟨"vto_copy_3","candidate_vto_copy_3",134217728⟩

attribute [local irreducible] runOriginal30 runCandidate30 in
theorem pairedAt30 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_vadd_4 : 134217728 ≤ limits "vadd_4") (cap_candidate_vadd_4 : 134217728 ≤ limits "candidate_vadd_4") (cap_vto_copy_3 : 134217728 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 134217728 ≤ limits "candidate_vto_copy_3") (same0 : ∀ off, off < 134217728 → s.mem "vadd_4" off = t.mem "candidate_vadd_4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal30 rows).surfaceBody (widthCandidate30 rows).surfaceBody
      ⟨"vto_copy_3","candidate_vto_copy_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal30 rest rows s limits cap_vadd_4 fit (fit.trans cap_vto_copy_3)
  have rightSafe := safeCandidate30 rest rows t limits cap_candidate_vadd_4 fit (fit.trans cap_candidate_vto_copy_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal30 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate30 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_3" i=b.mem "candidate_vto_copy_3" i
    rw [ha,hb]
    exact values30 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal30 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate30 rest rows t r i outside

theorem pairedStage30 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_4 : 134217728 ≤ limits "vadd_4") (cap_candidate_vadd_4 : 134217728 ≤ limits "candidate_vadd_4") (cap_vto_copy_3 : 134217728 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 134217728 ≤ limits "candidate_vto_copy_3") (same0 : ∀ off, off < 134217728 → s.mem "vadd_4" off = t.mem "candidate_vadd_4" off) :
    ∃ a b, StageResult (model rest) limits original30.surfaceBody candidate30.surfaceBody written30 s t a b := by
  simpa only [widthOriginal30_exact,widthCandidate30_exact,written30] using
    pairedAt30 rest limits s t 134217728 (Nat.le_refl _) cap_vadd_4 cap_candidate_vadd_4 cap_vto_copy_3 cap_candidate_vto_copy_3 same0

#axiomsClean pairedAt30

#axiomsClean pairedStage30
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
