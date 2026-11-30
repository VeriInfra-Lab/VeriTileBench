import bench.pretrain_kernels.tasks.local_fused_hc_pre_dfn.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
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
  let vmul_8_ptr : RegionName := "vmul_8"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = tl.where((((r22_z % $(8)) >= $(0)) & ((r22_z % $(8)) < $(4)) & (((r22_z % $(8)) - $(0)) % $(1) == $(0))), tl.load($(vmul_8_ptr) + ((((r22_z / $(32768)) % $(2)) * $(16384)) + (((r22_z / $(8)) % $(4096)) * $(4)) + (((r22_z % $(8)) - $(0)) % $(4))), dtype=tl.float32), 0.0)
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(vslice_backward_1_ptr) + r22_z, r22_value)
  }

theorem widthOriginal22_exact : widthOriginal22 65536=original22 := rfl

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
    (lower0 : 32768≤b "vmul_8") (fit : rows≤65536) (out : rows≤b "vslice_backward_1") :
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
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_1" ∨ rows ≤ i) :
    (runOriginal22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal22]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_1" _ _ r i outside

#axiomsClean safeOriginal22
#axiomsClean frameOriginal22

def widthCandidate22 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = tl.where((((r22_z % $(8)) >= $(0)) & ((r22_z % $(8)) < $(4)) & (((r22_z % $(8)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vmul_8_ptr) + ((((r22_z / $(32768)) % $(2)) * $(16384)) + (((r22_z / $(8)) % $(4096)) * $(4)) + (((r22_z % $(8)) - $(0)) % $(4))), dtype=tl.float32), 0.0)
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(candidate_vslice_backward_1_ptr) + r22_z, r22_value)
  }

theorem widthCandidate22_exact : widthCandidate22 65536=candidate22 := rfl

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
    (lower0 : 32768≤b "candidate_vmul_8") (fit : rows≤65536) (out : rows≤b "candidate_vslice_backward_1") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_1" ∨ rows ≤ i) :
    (runCandidate22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate22]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_1" _ _ r i outside

#axiomsClean safeCandidate22
#axiomsClean frameCandidate22

theorem values22 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<32768 → s.mem "vmul_8" off=t.mem "candidate_vmul_8" off)
    (j : Fin rows) :
    (runOriginal22 rest rows s).val.mem "vslice_backward_1" j.val =
      (runCandidate22 rest rows t).val.mem "candidate_vslice_backward_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal22,runCandidate22]
  rw [PointwiseScratch.dense_at rows "vslice_backward_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values22

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written22 : RegionPair := ⟨"vslice_backward_1","candidate_vslice_backward_1",65536⟩

attribute [local irreducible] runOriginal22 runCandidate22 in
theorem pairedAt22 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_8 : 32768 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 32768 ≤ limits "candidate_vmul_8") (cap_vslice_backward_1 : 65536 ≤ limits "vslice_backward_1") (cap_candidate_vslice_backward_1 : 65536 ≤ limits "candidate_vslice_backward_1") (same0 : ∀ off, off < 32768 → s.mem "vmul_8" off = t.mem "candidate_vmul_8" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal22 rows).surfaceBody (widthCandidate22 rows).surfaceBody
      ⟨"vslice_backward_1","candidate_vslice_backward_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal22 rest rows s limits cap_vmul_8 fit (fit.trans cap_vslice_backward_1)
  have rightSafe := safeCandidate22 rest rows t limits cap_candidate_vmul_8 fit (fit.trans cap_candidate_vslice_backward_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal22 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate22 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_1" i=b.mem "candidate_vslice_backward_1" i
    rw [ha,hb]
    exact values22 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal22 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate22 rest rows t r i outside

theorem pairedStage22 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_8 : 32768 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 32768 ≤ limits "candidate_vmul_8") (cap_vslice_backward_1 : 65536 ≤ limits "vslice_backward_1") (cap_candidate_vslice_backward_1 : 65536 ≤ limits "candidate_vslice_backward_1") (same0 : ∀ off, off < 32768 → s.mem "vmul_8" off = t.mem "candidate_vmul_8" off) :
    ∃ a b, StageResult (model rest) limits original22.surfaceBody candidate22.surfaceBody written22 s t a b := by
  simpa only [widthOriginal22_exact,widthCandidate22_exact,written22] using
    pairedAt22 rest limits s t 65536 (Nat.le_refl _) cap_vmul_8 cap_candidate_vmul_8 cap_vslice_backward_1 cap_candidate_vslice_backward_1 same0

#axiomsClean pairedAt22

#axiomsClean pairedStage22
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
