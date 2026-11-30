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

def widthOriginal114 (rows : Nat) : ComputeKernel :=
  let vmul_23_ptr : RegionName := "vmul_23"
  let vmul_26_ptr : RegionName := "vmul_26"
  let vadd_13_ptr : RegionName := "vadd_13"
  triton {
    r114_z = tl.arange($(rows))
    r114_value = (tl.load($(vmul_23_ptr) + ((((r114_z / $(4096)) % $(2)) * $(4096)) + (((r114_z / $(32)) % $(128)) * $(32)) + (r114_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_26_ptr) + ((((r114_z / $(4096)) % $(2)) * $(4096)) + (((r114_z / $(32)) % $(128)) * $(32)) + (r114_z % $(32))), dtype=tl.bfloat16))
    r114_value = r114_value.to(tl.bfloat16)
    r114_value = tl.broadcast_to(r114_value, [$(rows)])
    tl.store($(vadd_13_ptr) + r114_z, r114_value)
  }

theorem widthOriginal114_exact : widthOriginal114 8192=original114 := rfl

def runOriginal114 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal114 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal114,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal114 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vmul_23") (lower1 : 8192≤b "vmul_26") (fit : rows≤8192) (out : rows≤b "vadd_13") :
    Safety.traceSafeList (model rest) b (widthOriginal114 rows).surfaceBody s := by
  simp [widthOriginal114,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal114 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_13" ∨ rows ≤ i) :
    (runOriginal114 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal114]
  exact DenseRoundtrip.dense_frame rows "vadd_13" _ _ r i outside

#axiomsClean safeOriginal114
#axiomsClean frameOriginal114

def widthCandidate114 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_23_ptr : RegionName := "candidate_vmul_23"
  let candidate_vmul_26_ptr : RegionName := "candidate_vmul_26"
  let candidate_vadd_13_ptr : RegionName := "candidate_vadd_13"
  triton {
    r114_z = tl.arange($(rows))
    r114_value = (tl.load($(candidate_vmul_23_ptr) + ((((r114_z / $(4096)) % $(2)) * $(4096)) + (((r114_z / $(32)) % $(128)) * $(32)) + (r114_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_26_ptr) + ((((r114_z / $(4096)) % $(2)) * $(4096)) + (((r114_z / $(32)) % $(128)) * $(32)) + (r114_z % $(32))), dtype=tl.bfloat16))
    r114_value = r114_value.to(tl.bfloat16)
    r114_value = tl.broadcast_to(r114_value, [$(rows)])
    tl.store($(candidate_vadd_13_ptr) + r114_z, r114_value)
  }

theorem widthCandidate114_exact : widthCandidate114 8192=candidate114 := rfl

def runCandidate114 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate114 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate114,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate114 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vmul_23") (lower1 : 8192≤b "candidate_vmul_26") (fit : rows≤8192) (out : rows≤b "candidate_vadd_13") :
    Safety.traceSafeList (model rest) b (widthCandidate114 rows).surfaceBody s := by
  simp [widthCandidate114,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate114 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_13" ∨ rows ≤ i) :
    (runCandidate114 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate114]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_13" _ _ r i outside

#axiomsClean safeCandidate114
#axiomsClean frameCandidate114

theorem values114 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<8192 → s.mem "vmul_23" off=t.mem "candidate_vmul_23" off) (same1 : ∀ off, off<8192 → s.mem "vmul_26" off=t.mem "candidate_vmul_26" off)
    (j : Fin rows) :
    (runOriginal114 rest rows s).val.mem "vadd_13" j.val =
      (runCandidate114 rest rows t).val.mem "candidate_vadd_13" j.val := by
  have inside := j.isLt
  simp only [runOriginal114,runCandidate114]
  rw [PointwiseScratch.dense_at rows "vadd_13" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_13" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values114

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written114 : RegionPair := ⟨"vadd_13","candidate_vadd_13",8192⟩

attribute [local irreducible] runOriginal114 runCandidate114 in
theorem pairedAt114 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vmul_23 : 8192 ≤ limits "vmul_23") (cap_vmul_26 : 8192 ≤ limits "vmul_26") (cap_candidate_vmul_23 : 8192 ≤ limits "candidate_vmul_23") (cap_candidate_vmul_26 : 8192 ≤ limits "candidate_vmul_26") (cap_vadd_13 : 8192 ≤ limits "vadd_13") (cap_candidate_vadd_13 : 8192 ≤ limits "candidate_vadd_13") (same0 : ∀ off, off < 8192 → s.mem "vmul_23" off = t.mem "candidate_vmul_23" off) (same1 : ∀ off, off < 8192 → s.mem "vmul_26" off = t.mem "candidate_vmul_26" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal114 rows).surfaceBody (widthCandidate114 rows).surfaceBody
      ⟨"vadd_13","candidate_vadd_13",rows⟩ s t a b := by
  have leftSafe := safeOriginal114 rest rows s limits cap_vmul_23 cap_vmul_26 fit (fit.trans cap_vadd_13)
  have rightSafe := safeCandidate114 rest rows t limits cap_candidate_vmul_23 cap_candidate_vmul_26 fit (fit.trans cap_candidate_vadd_13)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal114 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate114 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_13" i=b.mem "candidate_vadd_13" i
    rw [ha,hb]
    exact values114 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal114 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate114 rest rows t r i outside

theorem pairedStage114 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_23 : 8192 ≤ limits "vmul_23") (cap_vmul_26 : 8192 ≤ limits "vmul_26") (cap_candidate_vmul_23 : 8192 ≤ limits "candidate_vmul_23") (cap_candidate_vmul_26 : 8192 ≤ limits "candidate_vmul_26") (cap_vadd_13 : 8192 ≤ limits "vadd_13") (cap_candidate_vadd_13 : 8192 ≤ limits "candidate_vadd_13") (same0 : ∀ off, off < 8192 → s.mem "vmul_23" off = t.mem "candidate_vmul_23" off) (same1 : ∀ off, off < 8192 → s.mem "vmul_26" off = t.mem "candidate_vmul_26" off) :
    ∃ a b, StageResult (model rest) limits original114.surfaceBody candidate114.surfaceBody written114 s t a b := by
  simpa only [widthOriginal114_exact,widthCandidate114_exact,written114] using
    pairedAt114 rest limits s t 8192 (Nat.le_refl _) cap_vmul_23 cap_vmul_26 cap_candidate_vmul_23 cap_candidate_vmul_26 cap_vadd_13 cap_candidate_vadd_13 same0 same1

#axiomsClean pairedAt114

#axiomsClean pairedStage114
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
