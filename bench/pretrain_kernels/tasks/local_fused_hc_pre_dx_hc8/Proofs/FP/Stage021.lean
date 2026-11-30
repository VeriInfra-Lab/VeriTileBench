import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal21 (rows : Nat) : ComputeKernel :=
  let vmul_8_ptr : RegionName := "vmul_8"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = tl.where((((r21_z % $(16)) >= $(8)) & ((r21_z % $(16)) < $(16)) & (((r21_z % $(16)) - $(8)) % $(1) == $(0))), tl.load($(vmul_8_ptr) + ((((r21_z / $(65536)) % $(2)) * $(32768)) + (((r21_z / $(16)) % $(4096)) * $(8)) + (((r21_z % $(16)) - $(8)) % $(8))), dtype=tl.float32), 0.0)
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(vslice_backward_ptr) + r21_z, r21_value)
  }

theorem widthOriginal21_exact : widthOriginal21 131072=original21 := rfl

def runOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal21 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_8") (fit : rows≤131072) (out : rows≤b "vslice_backward") :
    Safety.traceSafeList (model rest) b (widthOriginal21 rows).surfaceBody s := by
  simp [widthOriginal21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal21 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward" ∨ rows ≤ i) :
    (runOriginal21 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal21]
  exact DenseRoundtrip.dense_frame rows "vslice_backward" _ _ r i outside

#axiomsClean safeOriginal21
#axiomsClean frameOriginal21

def widthCandidate21 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = tl.where((((r21_z % $(16)) >= $(8)) & ((r21_z % $(16)) < $(16)) & (((r21_z % $(16)) - $(8)) % $(1) == $(0))), tl.load($(candidate_vmul_8_ptr) + ((((r21_z / $(65536)) % $(2)) * $(32768)) + (((r21_z / $(16)) % $(4096)) * $(8)) + (((r21_z % $(16)) - $(8)) % $(8))), dtype=tl.float32), 0.0)
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(candidate_vslice_backward_ptr) + r21_z, r21_value)
  }

theorem widthCandidate21_exact : widthCandidate21 131072=candidate21 := rfl

def runCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate21 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_8") (fit : rows≤131072) (out : rows≤b "candidate_vslice_backward") :
    Safety.traceSafeList (model rest) b (widthCandidate21 rows).surfaceBody s := by
  simp [widthCandidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate21 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward" ∨ rows ≤ i) :
    (runCandidate21 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate21]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward" _ _ r i outside

#axiomsClean safeCandidate21
#axiomsClean frameCandidate21

theorem values21 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<65536 → s.mem "vmul_8" off=t.mem "candidate_vmul_8" off)
    (j : Fin rows) :
    (runOriginal21 rest rows s).val.mem "vslice_backward" j.val =
      (runCandidate21 rest rows t).val.mem "candidate_vslice_backward" j.val := by
  have inside := j.isLt
  simp only [runOriginal21,runCandidate21]
  rw [PointwiseScratch.dense_at rows "vslice_backward" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values21

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written21 : RegionPair := ⟨"vslice_backward","candidate_vslice_backward",131072⟩

attribute [local irreducible] runOriginal21 runCandidate21 in
theorem pairedAt21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vmul_8 : 65536 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 65536 ≤ limits "candidate_vmul_8") (cap_vslice_backward : 131072 ≤ limits "vslice_backward") (cap_candidate_vslice_backward : 131072 ≤ limits "candidate_vslice_backward") (same0 : ∀ off, off < 65536 → s.mem "vmul_8" off = t.mem "candidate_vmul_8" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal21 rows).surfaceBody (widthCandidate21 rows).surfaceBody
      ⟨"vslice_backward","candidate_vslice_backward",rows⟩ s t a b := by
  have leftSafe := safeOriginal21 rest rows s limits cap_vmul_8 fit (fit.trans cap_vslice_backward)
  have rightSafe := safeCandidate21 rest rows t limits cap_candidate_vmul_8 fit (fit.trans cap_candidate_vslice_backward)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal21 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate21 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward" i=b.mem "candidate_vslice_backward" i
    rw [ha,hb]
    exact values21 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal21 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate21 rest rows t r i outside

theorem pairedStage21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_8 : 65536 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 65536 ≤ limits "candidate_vmul_8") (cap_vslice_backward : 131072 ≤ limits "vslice_backward") (cap_candidate_vslice_backward : 131072 ≤ limits "candidate_vslice_backward") (same0 : ∀ off, off < 65536 → s.mem "vmul_8" off = t.mem "candidate_vmul_8" off) :
    ∃ a b, StageResult (model rest) limits original21.surfaceBody candidate21.surfaceBody written21 s t a b := by
  simpa only [widthOriginal21_exact,widthCandidate21_exact,written21] using
    pairedAt21 rest limits s t 131072 (Nat.le_refl _) cap_vmul_8 cap_candidate_vmul_8 cap_vslice_backward cap_candidate_vslice_backward same0

#axiomsClean pairedAt21

#axiomsClean pairedStage21
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
