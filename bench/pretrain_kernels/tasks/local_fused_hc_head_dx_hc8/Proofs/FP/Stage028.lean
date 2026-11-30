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

def widthOriginal28 (rows : Nat) : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vmul_10_ptr : RegionName := "vmul_10"
  let vmul_11_ptr : RegionName := "vmul_11"
  triton {
    r28_z = tl.arange($(rows))
    r28_value = (tl.load($(vdiv_ptr) + ((((r28_z / $(67108864)) % $(2)) * $(67108864)) + (((r28_z / $(16384)) % $(4096)) * $(16384)) + (r28_z % $(16384))), dtype=tl.float32) * tl.load($(vmul_10_ptr) + ((((r28_z / $(67108864)) % $(2)) * $(67108864)) + (((r28_z / $(16384)) % $(4096)) * $(16384)) + (r28_z % $(16384))), dtype=tl.float32))
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(rows)])
    tl.store($(vmul_11_ptr) + r28_z, r28_value)
  }

theorem widthOriginal28_exact : widthOriginal28 134217728=original28 := rfl

def runOriginal28 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal28 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal28 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "vdiv") (lower1 : 134217728≤b "vmul_10") (fit : rows≤134217728) (out : rows≤b "vmul_11") :
    Safety.traceSafeList (model rest) b (widthOriginal28 rows).surfaceBody s := by
  simp [widthOriginal28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal28 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_11" ∨ rows ≤ i) :
    (runOriginal28 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal28]
  exact DenseRoundtrip.dense_frame rows "vmul_11" _ _ r i outside

#axiomsClean safeOriginal28
#axiomsClean frameOriginal28

def widthCandidate28 (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  let candidate_vmul_11_ptr : RegionName := "candidate_vmul_11"
  triton {
    r28_z = tl.arange($(rows))
    r28_value = (tl.load($(candidate_vdiv_ptr) + ((((r28_z / $(67108864)) % $(2)) * $(67108864)) + (((r28_z / $(16384)) % $(4096)) * $(16384)) + (r28_z % $(16384))), dtype=tl.float32) * tl.load($(candidate_vmul_10_ptr) + ((((r28_z / $(67108864)) % $(2)) * $(67108864)) + (((r28_z / $(16384)) % $(4096)) * $(16384)) + (r28_z % $(16384))), dtype=tl.float32))
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(rows)])
    tl.store($(candidate_vmul_11_ptr) + r28_z, r28_value)
  }

theorem widthCandidate28_exact : widthCandidate28 134217728=candidate28 := rfl

def runCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate28 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "candidate_vdiv") (lower1 : 134217728≤b "candidate_vmul_10") (fit : rows≤134217728) (out : rows≤b "candidate_vmul_11") :
    Safety.traceSafeList (model rest) b (widthCandidate28 rows).surfaceBody s := by
  simp [widthCandidate28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_11" ∨ rows ≤ i) :
    (runCandidate28 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate28]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_11" _ _ r i outside

#axiomsClean safeCandidate28
#axiomsClean frameCandidate28

theorem values28 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤134217728)
    (same0 : ∀ off, off<134217728 → s.mem "vdiv" off=t.mem "candidate_vdiv" off) (same1 : ∀ off, off<134217728 → s.mem "vmul_10" off=t.mem "candidate_vmul_10" off)
    (j : Fin rows) :
    (runOriginal28 rest rows s).val.mem "vmul_11" j.val =
      (runCandidate28 rest rows t).val.mem "candidate_vmul_11" j.val := by
  have inside := j.isLt
  simp only [runOriginal28,runCandidate28]
  rw [PointwiseScratch.dense_at rows "vmul_11" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_11" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values28

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written28 : RegionPair := ⟨"vmul_11","candidate_vmul_11",134217728⟩

attribute [local irreducible] runOriginal28 runCandidate28 in
theorem pairedAt28 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_vdiv : 134217728 ≤ limits "vdiv") (cap_vmul_10 : 134217728 ≤ limits "vmul_10") (cap_candidate_vdiv : 134217728 ≤ limits "candidate_vdiv") (cap_candidate_vmul_10 : 134217728 ≤ limits "candidate_vmul_10") (cap_vmul_11 : 134217728 ≤ limits "vmul_11") (cap_candidate_vmul_11 : 134217728 ≤ limits "candidate_vmul_11") (same0 : ∀ off, off < 134217728 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) (same1 : ∀ off, off < 134217728 → s.mem "vmul_10" off = t.mem "candidate_vmul_10" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal28 rows).surfaceBody (widthCandidate28 rows).surfaceBody
      ⟨"vmul_11","candidate_vmul_11",rows⟩ s t a b := by
  have leftSafe := safeOriginal28 rest rows s limits cap_vdiv cap_vmul_10 fit (fit.trans cap_vmul_11)
  have rightSafe := safeCandidate28 rest rows t limits cap_candidate_vdiv cap_candidate_vmul_10 fit (fit.trans cap_candidate_vmul_11)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal28 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate28 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_11" i=b.mem "candidate_vmul_11" i
    rw [ha,hb]
    exact values28 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal28 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate28 rest rows t r i outside

theorem pairedStage28 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vdiv : 134217728 ≤ limits "vdiv") (cap_vmul_10 : 134217728 ≤ limits "vmul_10") (cap_candidate_vdiv : 134217728 ≤ limits "candidate_vdiv") (cap_candidate_vmul_10 : 134217728 ≤ limits "candidate_vmul_10") (cap_vmul_11 : 134217728 ≤ limits "vmul_11") (cap_candidate_vmul_11 : 134217728 ≤ limits "candidate_vmul_11") (same0 : ∀ off, off < 134217728 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) (same1 : ∀ off, off < 134217728 → s.mem "vmul_10" off = t.mem "candidate_vmul_10" off) :
    ∃ a b, StageResult (model rest) limits original28.surfaceBody candidate28.surfaceBody written28 s t a b := by
  simpa only [widthOriginal28_exact,widthCandidate28_exact,written28] using
    pairedAt28 rest limits s t 134217728 (Nat.le_refl _) cap_vdiv cap_vmul_10 cap_candidate_vdiv cap_candidate_vmul_10 cap_vmul_11 cap_candidate_vmul_11 same0 same1

#axiomsClean pairedAt28

#axiomsClean pairedStage28
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
