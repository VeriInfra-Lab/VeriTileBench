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

def widthOriginal1 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vpow_1_ptr : RegionName := "vpow_1"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = ((tl.load($(vto_copy_ptr) + ((((r1_z / $(67108864)) % $(2)) * $(67108864)) + (((r1_z / $(16384)) % $(4096)) * $(16384)) + (r1_z % $(16384))), dtype=tl.float32)) * (tl.load($(vto_copy_ptr) + ((((r1_z / $(67108864)) % $(2)) * $(67108864)) + (((r1_z / $(16384)) % $(4096)) * $(16384)) + (r1_z % $(16384))), dtype=tl.float32)))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(vpow_1_ptr) + r1_z, r1_value)
  }

theorem widthOriginal1_exact : widthOriginal1 134217728=original1 := rfl

def runOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "vto_copy") (fit : rows≤134217728) (out : rows≤b "vpow_1") :
    Safety.traceSafeList (model rest) b (widthOriginal1 rows).surfaceBody s := by
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vpow_1" ∨ rows ≤ i) :
    (runOriginal1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal1]
  exact DenseRoundtrip.dense_frame rows "vpow_1" _ _ r i outside

#axiomsClean safeOriginal1
#axiomsClean frameOriginal1

def widthCandidate1 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vpow_1_ptr : RegionName := "candidate_vpow_1"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = ((tl.load($(candidate_vto_copy_ptr) + ((((r1_z / $(67108864)) % $(2)) * $(67108864)) + (((r1_z / $(16384)) % $(4096)) * $(16384)) + (r1_z % $(16384))), dtype=tl.float32)) * (tl.load($(candidate_vto_copy_ptr) + ((((r1_z / $(67108864)) % $(2)) * $(67108864)) + (((r1_z / $(16384)) % $(4096)) * $(16384)) + (r1_z % $(16384))), dtype=tl.float32)))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(candidate_vpow_1_ptr) + r1_z, r1_value)
  }

theorem widthCandidate1_exact : widthCandidate1 134217728=candidate1 := rfl

def runCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "candidate_vto_copy") (fit : rows≤134217728) (out : rows≤b "candidate_vpow_1") :
    Safety.traceSafeList (model rest) b (widthCandidate1 rows).surfaceBody s := by
  simp [widthCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vpow_1" ∨ rows ≤ i) :
    (runCandidate1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate1]
  exact DenseRoundtrip.dense_frame rows "candidate_vpow_1" _ _ r i outside

#axiomsClean safeCandidate1
#axiomsClean frameCandidate1

theorem values1 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤134217728)
    (same0 : ∀ off, off<134217728 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off)
    (j : Fin rows) :
    (runOriginal1 rest rows s).val.mem "vpow_1" j.val =
      (runCandidate1 rest rows t).val.mem "candidate_vpow_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal1,runCandidate1]
  rw [PointwiseScratch.dense_at rows "vpow_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vpow_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values1

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written1 : RegionPair := ⟨"vpow_1","candidate_vpow_1",134217728⟩

attribute [local irreducible] runOriginal1 runCandidate1 in
theorem pairedAt1 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_vto_copy : 134217728 ≤ limits "vto_copy") (cap_candidate_vto_copy : 134217728 ≤ limits "candidate_vto_copy") (cap_vpow_1 : 134217728 ≤ limits "vpow_1") (cap_candidate_vpow_1 : 134217728 ≤ limits "candidate_vpow_1") (same0 : ∀ off, off < 134217728 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal1 rows).surfaceBody (widthCandidate1 rows).surfaceBody
      ⟨"vpow_1","candidate_vpow_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal1 rest rows s limits cap_vto_copy fit (fit.trans cap_vpow_1)
  have rightSafe := safeCandidate1 rest rows t limits cap_candidate_vto_copy fit (fit.trans cap_candidate_vpow_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal1 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate1 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vpow_1" i=b.mem "candidate_vpow_1" i
    rw [ha,hb]
    exact values1 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal1 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate1 rest rows t r i outside

theorem pairedStage1 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy : 134217728 ≤ limits "vto_copy") (cap_candidate_vto_copy : 134217728 ≤ limits "candidate_vto_copy") (cap_vpow_1 : 134217728 ≤ limits "vpow_1") (cap_candidate_vpow_1 : 134217728 ≤ limits "candidate_vpow_1") (same0 : ∀ off, off < 134217728 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits original1.surfaceBody candidate1.surfaceBody written1 s t a b := by
  simpa only [widthOriginal1_exact,widthCandidate1_exact,written1] using
    pairedAt1 rest limits s t 134217728 (Nat.le_refl _) cap_vto_copy cap_candidate_vto_copy cap_vpow_1 cap_candidate_vpow_1 same0

#axiomsClean pairedAt1

#axiomsClean pairedStage1
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
