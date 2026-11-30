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

def widthOriginal109 (rows : Nat) : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vmul_24_ptr : RegionName := "vmul_24"
  triton {
    r109_z = tl.arange($(rows))
    r109_value = (tl.load($(vsum_1_ptr) + ((((r109_z / $(4096)) % $(2)) * $(8192)) + (((r109_z / $(32)) % $(128)) * $(64)) + (r109_z % $(32)) + $(32)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r109_value = r109_value.to(tl.bfloat16)
    r109_value = tl.broadcast_to(r109_value, [$(rows)])
    tl.store($(vmul_24_ptr) + r109_z, r109_value)
  }

theorem widthOriginal109_exact : widthOriginal109 8192=original109 := rfl

def runOriginal109 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal109 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal109,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal109 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vsum_1") (fit : rows≤8192) (out : rows≤b "vmul_24") :
    Safety.traceSafeList (model rest) b (widthOriginal109 rows).surfaceBody s := by
  simp [widthOriginal109,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal109 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_24" ∨ rows ≤ i) :
    (runOriginal109 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal109]
  exact DenseRoundtrip.dense_frame rows "vmul_24" _ _ r i outside

#axiomsClean safeOriginal109
#axiomsClean frameOriginal109

def widthCandidate109 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vmul_24_ptr : RegionName := "candidate_vmul_24"
  triton {
    r109_z = tl.arange($(rows))
    r109_value = (tl.load($(candidate_vsum_1_ptr) + ((((r109_z / $(4096)) % $(2)) * $(8192)) + (((r109_z / $(32)) % $(128)) * $(64)) + (r109_z % $(32)) + $(32)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r109_value = r109_value.to(tl.bfloat16)
    r109_value = tl.broadcast_to(r109_value, [$(rows)])
    tl.store($(candidate_vmul_24_ptr) + r109_z, r109_value)
  }

theorem widthCandidate109_exact : widthCandidate109 8192=candidate109 := rfl

def runCandidate109 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate109 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate109,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate109 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vsum_1") (fit : rows≤8192) (out : rows≤b "candidate_vmul_24") :
    Safety.traceSafeList (model rest) b (widthCandidate109 rows).surfaceBody s := by
  simp [widthCandidate109,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate109 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_24" ∨ rows ≤ i) :
    (runCandidate109 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate109]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_24" _ _ r i outside

#axiomsClean safeCandidate109
#axiomsClean frameCandidate109

theorem values109 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<16384 → s.mem "vsum_1" off=t.mem "candidate_vsum_1" off)
    (j : Fin rows) :
    (runOriginal109 rest rows s).val.mem "vmul_24" j.val =
      (runCandidate109 rest rows t).val.mem "candidate_vmul_24" j.val := by
  have inside := j.isLt
  simp only [runOriginal109,runCandidate109]
  rw [PointwiseScratch.dense_at rows "vmul_24" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_24" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values109

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written109 : RegionPair := ⟨"vmul_24","candidate_vmul_24",8192⟩

attribute [local irreducible] runOriginal109 runCandidate109 in
theorem pairedAt109 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vsum_1 : 16384 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 16384 ≤ limits "candidate_vsum_1") (cap_vmul_24 : 8192 ≤ limits "vmul_24") (cap_candidate_vmul_24 : 8192 ≤ limits "candidate_vmul_24") (same0 : ∀ off, off < 16384 → s.mem "vsum_1" off = t.mem "candidate_vsum_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal109 rows).surfaceBody (widthCandidate109 rows).surfaceBody
      ⟨"vmul_24","candidate_vmul_24",rows⟩ s t a b := by
  have leftSafe := safeOriginal109 rest rows s limits cap_vsum_1 fit (fit.trans cap_vmul_24)
  have rightSafe := safeCandidate109 rest rows t limits cap_candidate_vsum_1 fit (fit.trans cap_candidate_vmul_24)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal109 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate109 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_24" i=b.mem "candidate_vmul_24" i
    rw [ha,hb]
    exact values109 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal109 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate109 rest rows t r i outside

theorem pairedStage109 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_1 : 16384 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 16384 ≤ limits "candidate_vsum_1") (cap_vmul_24 : 8192 ≤ limits "vmul_24") (cap_candidate_vmul_24 : 8192 ≤ limits "candidate_vmul_24") (same0 : ∀ off, off < 16384 → s.mem "vsum_1" off = t.mem "candidate_vsum_1" off) :
    ∃ a b, StageResult (model rest) limits original109.surfaceBody candidate109.surfaceBody written109 s t a b := by
  simpa only [widthOriginal109_exact,widthCandidate109_exact,written109] using
    pairedAt109 rest limits s t 8192 (Nat.le_refl _) cap_vsum_1 cap_candidate_vsum_1 cap_vmul_24 cap_candidate_vmul_24 same0

#axiomsClean pairedAt109

#axiomsClean pairedStage109
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
