import bench.pretrain_kernels.tasks.local_fused_hc_pre_y_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreYFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal12 (rows : Nat) : ComputeKernel :=
  let vmul_4_ptr : RegionName := "vmul_4"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r12_z = tl.arange($(rows))
    r12_lane = tl.arange($(4))
    r12_value = tl.sum(tl.load($(vmul_4_ptr) + ((((r12_z[:, None] / $(8388608)) % $(2)) * $(33554432)) + (((r12_z[:, None] / $(2048)) % $(4096)) * $(8192)) + (r12_lane[None, :] * $(2048)) + (r12_z[:, None] % $(2048))), dtype=tl.float32), axis=1)
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(vsum_1_ptr) + r12_z, r12_value)
  }

theorem widthOriginal12_exact : widthOriginal12 16777216=original12 := rfl

def runOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 67108864≤b "vmul_4") (fit : rows≤16777216) (out : rows≤b "vsum_1") :
    Safety.traceSafeList (model rest) b (widthOriginal12 rows).surfaceBody s := by
  simp [widthOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsum_1" ∨ rows ≤ i) :
    (runOriginal12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal12]
  exact DenseRoundtrip.dense_frame rows "vsum_1" _ _ r i outside

#axiomsClean safeOriginal12
#axiomsClean frameOriginal12

def widthCandidate12 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r12_z = tl.arange($(rows))
    r12_lane = tl.arange($(4))
    r12_value = tl.sum(tl.load($(candidate_vmul_4_ptr) + ((((r12_z[:, None] / $(8388608)) % $(2)) * $(33554432)) + (((r12_z[:, None] / $(2048)) % $(4096)) * $(8192)) + (r12_lane[None, :] * $(2048)) + (r12_z[:, None] % $(2048))), dtype=tl.float32), axis=1)
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(candidate_vsum_1_ptr) + r12_z, r12_value)
  }

theorem widthCandidate12_exact : widthCandidate12 16777216=candidate12 := rfl

def runCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 67108864≤b "candidate_vmul_4") (fit : rows≤16777216) (out : rows≤b "candidate_vsum_1") :
    Safety.traceSafeList (model rest) b (widthCandidate12 rows).surfaceBody s := by
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_1" ∨ rows ≤ i) :
    (runCandidate12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate12]
  exact DenseRoundtrip.dense_frame rows "candidate_vsum_1" _ _ r i outside

#axiomsClean safeCandidate12
#axiomsClean frameCandidate12

theorem values12 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤16777216)
    (same0 : ∀ off, off<67108864 → s.mem "vmul_4" off=t.mem "candidate_vmul_4" off)
    (j : Fin rows) :
    (runOriginal12 rest rows s).val.mem "vsum_1" j.val =
      (runCandidate12 rest rows t).val.mem "candidate_vsum_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal12,runCandidate12]
  rw [PointwiseScratch.dense_at rows "vsum_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsum_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values12

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreYFwd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreYFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written12 : RegionPair := ⟨"vsum_1","candidate_vsum_1",16777216⟩

attribute [local irreducible] runOriginal12 runCandidate12 in
theorem pairedAt12 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16777216) (cap_vmul_4 : 67108864 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 67108864 ≤ limits "candidate_vmul_4") (cap_vsum_1 : 16777216 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 16777216 ≤ limits "candidate_vsum_1") (same0 : ∀ off, off < 67108864 → s.mem "vmul_4" off = t.mem "candidate_vmul_4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal12 rows).surfaceBody (widthCandidate12 rows).surfaceBody
      ⟨"vsum_1","candidate_vsum_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal12 rest rows s limits cap_vmul_4 fit (fit.trans cap_vsum_1)
  have rightSafe := safeCandidate12 rest rows t limits cap_candidate_vmul_4 fit (fit.trans cap_candidate_vsum_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal12 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate12 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsum_1" i=b.mem "candidate_vsum_1" i
    rw [ha,hb]
    exact values12 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal12 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate12 rest rows t r i outside

theorem pairedStage12 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_4 : 67108864 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 67108864 ≤ limits "candidate_vmul_4") (cap_vsum_1 : 16777216 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 16777216 ≤ limits "candidate_vsum_1") (same0 : ∀ off, off < 67108864 → s.mem "vmul_4" off = t.mem "candidate_vmul_4" off) :
    ∃ a b, StageResult (model rest) limits original12.surfaceBody candidate12.surfaceBody written12 s t a b := by
  simpa only [widthOriginal12_exact,widthCandidate12_exact,written12] using
    pairedAt12 rest limits s t 16777216 (Nat.le_refl _) cap_vmul_4 cap_candidate_vmul_4 cap_vsum_1 cap_candidate_vsum_1 same0

#axiomsClean pairedAt12

#axiomsClean pairedStage12
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreYFwd
