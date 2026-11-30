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

def widthOriginal113 (rows : Nat) : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vmul_26_ptr : RegionName := "vmul_26"
  triton {
    r113_z = tl.arange($(rows))
    r113_value = (tl.load($(vsum_1_ptr) + ((((r113_z / $(4096)) % $(2)) * $(8192)) + (((r113_z / $(32)) % $(128)) * $(64)) + (r113_z % $(32))), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r113_value = r113_value.to(tl.bfloat16)
    r113_value = tl.broadcast_to(r113_value, [$(rows)])
    tl.store($(vmul_26_ptr) + r113_z, r113_value)
  }

theorem widthOriginal113_exact : widthOriginal113 8192=original113 := rfl

def runOriginal113 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal113 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal113,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal113 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vsum_1") (fit : rows≤8192) (out : rows≤b "vmul_26") :
    Safety.traceSafeList (model rest) b (widthOriginal113 rows).surfaceBody s := by
  simp [widthOriginal113,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal113 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_26" ∨ rows ≤ i) :
    (runOriginal113 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal113]
  exact DenseRoundtrip.dense_frame rows "vmul_26" _ _ r i outside

#axiomsClean safeOriginal113
#axiomsClean frameOriginal113

def widthCandidate113 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vmul_26_ptr : RegionName := "candidate_vmul_26"
  triton {
    r113_z = tl.arange($(rows))
    r113_value = (tl.load($(candidate_vsum_1_ptr) + ((((r113_z / $(4096)) % $(2)) * $(8192)) + (((r113_z / $(32)) % $(128)) * $(64)) + (r113_z % $(32))), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r113_value = r113_value.to(tl.bfloat16)
    r113_value = tl.broadcast_to(r113_value, [$(rows)])
    tl.store($(candidate_vmul_26_ptr) + r113_z, r113_value)
  }

theorem widthCandidate113_exact : widthCandidate113 8192=candidate113 := rfl

def runCandidate113 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate113 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate113,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate113 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vsum_1") (fit : rows≤8192) (out : rows≤b "candidate_vmul_26") :
    Safety.traceSafeList (model rest) b (widthCandidate113 rows).surfaceBody s := by
  simp [widthCandidate113,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate113 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_26" ∨ rows ≤ i) :
    (runCandidate113 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate113]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_26" _ _ r i outside

#axiomsClean safeCandidate113
#axiomsClean frameCandidate113

theorem values113 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<16384 → s.mem "vsum_1" off=t.mem "candidate_vsum_1" off)
    (j : Fin rows) :
    (runOriginal113 rest rows s).val.mem "vmul_26" j.val =
      (runCandidate113 rest rows t).val.mem "candidate_vmul_26" j.val := by
  have inside := j.isLt
  simp only [runOriginal113,runCandidate113]
  rw [PointwiseScratch.dense_at rows "vmul_26" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_26" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values113

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written113 : RegionPair := ⟨"vmul_26","candidate_vmul_26",8192⟩

attribute [local irreducible] runOriginal113 runCandidate113 in
theorem pairedAt113 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vsum_1 : 16384 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 16384 ≤ limits "candidate_vsum_1") (cap_vmul_26 : 8192 ≤ limits "vmul_26") (cap_candidate_vmul_26 : 8192 ≤ limits "candidate_vmul_26") (same0 : ∀ off, off < 16384 → s.mem "vsum_1" off = t.mem "candidate_vsum_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal113 rows).surfaceBody (widthCandidate113 rows).surfaceBody
      ⟨"vmul_26","candidate_vmul_26",rows⟩ s t a b := by
  have leftSafe := safeOriginal113 rest rows s limits cap_vsum_1 fit (fit.trans cap_vmul_26)
  have rightSafe := safeCandidate113 rest rows t limits cap_candidate_vsum_1 fit (fit.trans cap_candidate_vmul_26)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal113 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate113 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_26" i=b.mem "candidate_vmul_26" i
    rw [ha,hb]
    exact values113 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal113 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate113 rest rows t r i outside

theorem pairedStage113 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_1 : 16384 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 16384 ≤ limits "candidate_vsum_1") (cap_vmul_26 : 8192 ≤ limits "vmul_26") (cap_candidate_vmul_26 : 8192 ≤ limits "candidate_vmul_26") (same0 : ∀ off, off < 16384 → s.mem "vsum_1" off = t.mem "candidate_vsum_1" off) :
    ∃ a b, StageResult (model rest) limits original113.surfaceBody candidate113.surfaceBody written113 s t a b := by
  simpa only [widthOriginal113_exact,widthCandidate113_exact,written113] using
    pairedAt113 rest limits s t 8192 (Nat.le_refl _) cap_vsum_1 cap_candidate_vsum_1 cap_vmul_26 cap_candidate_vmul_26 same0

#axiomsClean pairedAt113

#axiomsClean pairedStage113
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
