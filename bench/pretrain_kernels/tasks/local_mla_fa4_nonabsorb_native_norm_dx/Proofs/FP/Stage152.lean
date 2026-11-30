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

def widthOriginal152 (rows : Nat) : ComputeKernel :=
  let vsum_3_ptr : RegionName := "vsum_3"
  let vmul_41_ptr : RegionName := "vmul_41"
  triton {
    r152_z = tl.arange($(rows))
    r152_value = (tl.load($(vsum_3_ptr) + ((((r152_z / $(128)) % $(2)) * $(128)) + (r152_z % $(128))), dtype=tl.float32) * -0.5)
    r152_value = r152_value.to(tl.float32)
    r152_value = tl.broadcast_to(r152_value, [$(rows)])
    tl.store($(vmul_41_ptr) + r152_z, r152_value)
  }

theorem widthOriginal152_exact : widthOriginal152 256=original152 := rfl

def runOriginal152 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal152 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal152,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal152 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vsum_3") (fit : rows≤256) (out : rows≤b "vmul_41") :
    Safety.traceSafeList (model rest) b (widthOriginal152 rows).surfaceBody s := by
  simp [widthOriginal152,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal152 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_41" ∨ rows ≤ i) :
    (runOriginal152 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal152]
  exact DenseRoundtrip.dense_frame rows "vmul_41" _ _ r i outside

#axiomsClean safeOriginal152
#axiomsClean frameOriginal152

def widthCandidate152 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vmul_41_ptr : RegionName := "candidate_vmul_41"
  triton {
    r152_z = tl.arange($(rows))
    r152_value = (tl.load($(candidate_vsum_3_ptr) + ((((r152_z / $(128)) % $(2)) * $(128)) + (r152_z % $(128))), dtype=tl.float32) * -0.5)
    r152_value = r152_value.to(tl.float32)
    r152_value = tl.broadcast_to(r152_value, [$(rows)])
    tl.store($(candidate_vmul_41_ptr) + r152_z, r152_value)
  }

theorem widthCandidate152_exact : widthCandidate152 256=candidate152 := rfl

def runCandidate152 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate152 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate152,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate152 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "candidate_vsum_3") (fit : rows≤256) (out : rows≤b "candidate_vmul_41") :
    Safety.traceSafeList (model rest) b (widthCandidate152 rows).surfaceBody s := by
  simp [widthCandidate152,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate152 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_41" ∨ rows ≤ i) :
    (runCandidate152 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate152]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_41" _ _ r i outside

#axiomsClean safeCandidate152
#axiomsClean frameCandidate152

theorem values152 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<256 → s.mem "vsum_3" off=t.mem "candidate_vsum_3" off)
    (j : Fin rows) :
    (runOriginal152 rest rows s).val.mem "vmul_41" j.val =
      (runCandidate152 rest rows t).val.mem "candidate_vmul_41" j.val := by
  have inside := j.isLt
  simp only [runOriginal152,runCandidate152]
  rw [PointwiseScratch.dense_at rows "vmul_41" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_41" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values152

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written152 : RegionPair := ⟨"vmul_41","candidate_vmul_41",256⟩

attribute [local irreducible] runOriginal152 runCandidate152 in
theorem pairedAt152 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vsum_3 : 256 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 256 ≤ limits "candidate_vsum_3") (cap_vmul_41 : 256 ≤ limits "vmul_41") (cap_candidate_vmul_41 : 256 ≤ limits "candidate_vmul_41") (same0 : ∀ off, off < 256 → s.mem "vsum_3" off = t.mem "candidate_vsum_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal152 rows).surfaceBody (widthCandidate152 rows).surfaceBody
      ⟨"vmul_41","candidate_vmul_41",rows⟩ s t a b := by
  have leftSafe := safeOriginal152 rest rows s limits cap_vsum_3 fit (fit.trans cap_vmul_41)
  have rightSafe := safeCandidate152 rest rows t limits cap_candidate_vsum_3 fit (fit.trans cap_candidate_vmul_41)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal152 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate152 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_41" i=b.mem "candidate_vmul_41" i
    rw [ha,hb]
    exact values152 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal152 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate152 rest rows t r i outside

theorem pairedStage152 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_3 : 256 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 256 ≤ limits "candidate_vsum_3") (cap_vmul_41 : 256 ≤ limits "vmul_41") (cap_candidate_vmul_41 : 256 ≤ limits "candidate_vmul_41") (same0 : ∀ off, off < 256 → s.mem "vsum_3" off = t.mem "candidate_vsum_3" off) :
    ∃ a b, StageResult (model rest) limits original152.surfaceBody candidate152.surfaceBody written152 s t a b := by
  simpa only [widthOriginal152_exact,widthCandidate152_exact,written152] using
    pairedAt152 rest limits s t 256 (Nat.le_refl _) cap_vsum_3 cap_candidate_vsum_3 cap_vmul_41 cap_candidate_vmul_41 same0

#axiomsClean pairedAt152

#axiomsClean pairedStage152
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
