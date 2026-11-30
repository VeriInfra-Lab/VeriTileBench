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

def widthOriginal22 (rows : Nat) : ComputeKernel :=
  let vrsqrt_ptr : RegionName := "vrsqrt"
  let vpow_2_ptr : RegionName := "vpow_2"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = ((tl.load($(vrsqrt_ptr) + ((((r22_z / $(4096)) % $(2)) * $(4096)) + (r22_z % $(4096))), dtype=tl.float32)) * (tl.load($(vrsqrt_ptr) + ((((r22_z / $(4096)) % $(2)) * $(4096)) + (r22_z % $(4096))), dtype=tl.float32)) * (tl.load($(vrsqrt_ptr) + ((((r22_z / $(4096)) % $(2)) * $(4096)) + (r22_z % $(4096))), dtype=tl.float32)))
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(vpow_2_ptr) + r22_z, r22_value)
  }

theorem widthOriginal22_exact : widthOriginal22 8192=original22 := rfl

def runOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal22 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vrsqrt") (fit : rows≤8192) (out : rows≤b "vpow_2") :
    Safety.traceSafeList (model rest) b (widthOriginal22 rows).surfaceBody s := by
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vpow_2" ∨ rows ≤ i) :
    (runOriginal22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal22]
  exact DenseRoundtrip.dense_frame rows "vpow_2" _ _ r i outside

#axiomsClean safeOriginal22
#axiomsClean frameOriginal22

def widthCandidate22 (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  let candidate_vpow_2_ptr : RegionName := "candidate_vpow_2"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = ((tl.load($(candidate_vrsqrt_ptr) + ((((r22_z / $(4096)) % $(2)) * $(4096)) + (r22_z % $(4096))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_ptr) + ((((r22_z / $(4096)) % $(2)) * $(4096)) + (r22_z % $(4096))), dtype=tl.float32)) * (tl.load($(candidate_vrsqrt_ptr) + ((((r22_z / $(4096)) % $(2)) * $(4096)) + (r22_z % $(4096))), dtype=tl.float32)))
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(candidate_vpow_2_ptr) + r22_z, r22_value)
  }

theorem widthCandidate22_exact : widthCandidate22 8192=candidate22 := rfl

def runCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate22 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vrsqrt") (fit : rows≤8192) (out : rows≤b "candidate_vpow_2") :
    Safety.traceSafeList (model rest) b (widthCandidate22 rows).surfaceBody s := by
  simp [widthCandidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vpow_2" ∨ rows ≤ i) :
    (runCandidate22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate22]
  exact DenseRoundtrip.dense_frame rows "candidate_vpow_2" _ _ r i outside

#axiomsClean safeCandidate22
#axiomsClean frameCandidate22

theorem values22 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<8192 → s.mem "vrsqrt" off=t.mem "candidate_vrsqrt" off)
    (j : Fin rows) :
    (runOriginal22 rest rows s).val.mem "vpow_2" j.val =
      (runCandidate22 rest rows t).val.mem "candidate_vpow_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal22,runCandidate22]
  rw [PointwiseScratch.dense_at rows "vpow_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vpow_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values22

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written22 : RegionPair := ⟨"vpow_2","candidate_vpow_2",8192⟩

attribute [local irreducible] runOriginal22 runCandidate22 in
theorem pairedAt22 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vrsqrt : 8192 ≤ limits "vrsqrt") (cap_candidate_vrsqrt : 8192 ≤ limits "candidate_vrsqrt") (cap_vpow_2 : 8192 ≤ limits "vpow_2") (cap_candidate_vpow_2 : 8192 ≤ limits "candidate_vpow_2") (same0 : ∀ off, off < 8192 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal22 rows).surfaceBody (widthCandidate22 rows).surfaceBody
      ⟨"vpow_2","candidate_vpow_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal22 rest rows s limits cap_vrsqrt fit (fit.trans cap_vpow_2)
  have rightSafe := safeCandidate22 rest rows t limits cap_candidate_vrsqrt fit (fit.trans cap_candidate_vpow_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal22 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate22 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vpow_2" i=b.mem "candidate_vpow_2" i
    rw [ha,hb]
    exact values22 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal22 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate22 rest rows t r i outside

theorem pairedStage22 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vrsqrt : 8192 ≤ limits "vrsqrt") (cap_candidate_vrsqrt : 8192 ≤ limits "candidate_vrsqrt") (cap_vpow_2 : 8192 ≤ limits "vpow_2") (cap_candidate_vpow_2 : 8192 ≤ limits "candidate_vpow_2") (same0 : ∀ off, off < 8192 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits original22.surfaceBody candidate22.surfaceBody written22 s t a b := by
  simpa only [widthOriginal22_exact,widthCandidate22_exact,written22] using
    pairedAt22 rest limits s t 8192 (Nat.le_refl _) cap_vrsqrt cap_candidate_vrsqrt cap_vpow_2 cap_candidate_vpow_2 same0

#axiomsClean pairedAt22

#axiomsClean pairedStage22
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
