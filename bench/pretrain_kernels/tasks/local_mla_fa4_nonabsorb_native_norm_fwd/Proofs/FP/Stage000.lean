import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal0 (rows : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(512)) % $(256)) * $(512)) + (r0_z % $(512))), dtype=tl.float32) * 0.04419417382415922)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
  }

theorem widthOriginal0_exact : widthOriginal0 131072=original0 := rfl

def runOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "parameter0") (fit : rows≤131072) (out : rows≤b "vmul") :
    Safety.traceSafeList (model rest) b (widthOriginal0 rows).surfaceBody s := by
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul" ∨ rows ≤ i) :
    (runOriginal0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal0]
  exact DenseRoundtrip.dense_frame rows "vmul" _ _ r i outside

#axiomsClean safeOriginal0
#axiomsClean frameOriginal0

def widthCandidate0 (rows : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(512)) % $(256)) * $(512)) + (r0_z % $(512))), dtype=tl.float32) * 0.04419417382415922)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
  }

theorem widthCandidate0_exact : widthCandidate0 131072=candidate0 := rfl

def runCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "parameter0") (fit : rows≤131072) (out : rows≤b "candidate_vmul") :
    Safety.traceSafeList (model rest) b (widthCandidate0 rows).surfaceBody s := by
  simp [widthCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul" ∨ rows ≤ i) :
    (runCandidate0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate0]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul" _ _ r i outside

#axiomsClean safeCandidate0
#axiomsClean frameCandidate0

theorem values0 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "parameter0" off=t.mem "parameter0" off)
    (j : Fin rows) :
    (runOriginal0 rest rows s).val.mem "vmul" j.val =
      (runCandidate0 rest rows t).val.mem "candidate_vmul" j.val := by
  have inside := j.isLt
  simp only [runOriginal0,runCandidate0]
  rw [PointwiseScratch.dense_at rows "vmul" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values0

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written0 : RegionPair := ⟨"vmul","candidate_vmul",131072⟩

attribute [local irreducible] runOriginal0 runCandidate0 in
theorem pairedAt0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_parameter0 : 131072 ≤ limits "parameter0") (cap_vmul : 131072 ≤ limits "vmul") (cap_candidate_vmul : 131072 ≤ limits "candidate_vmul") (same0 : ∀ off, off < 131072 → s.mem "parameter0" off = t.mem "parameter0" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal0 rows).surfaceBody (widthCandidate0 rows).surfaceBody
      ⟨"vmul","candidate_vmul",rows⟩ s t a b := by
  have leftSafe := safeOriginal0 rest rows s limits cap_parameter0 fit (fit.trans cap_vmul)
  have rightSafe := safeCandidate0 rest rows t limits cap_parameter0 fit (fit.trans cap_candidate_vmul)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal0 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate0 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul" i=b.mem "candidate_vmul" i
    rw [ha,hb]
    exact values0 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal0 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate0 rest rows t r i outside

theorem pairedStage0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter0 : 131072 ≤ limits "parameter0") (cap_vmul : 131072 ≤ limits "vmul") (cap_candidate_vmul : 131072 ≤ limits "candidate_vmul") (same0 : ∀ off, off < 131072 → s.mem "parameter0" off = t.mem "parameter0" off) :
    ∃ a b, StageResult (model rest) limits original0.surfaceBody candidate0.surfaceBody written0 s t a b := by
  simpa only [widthOriginal0_exact,widthCandidate0_exact,written0] using
    pairedAt0 rest limits s t 131072 (Nat.le_refl _) cap_parameter0 cap_vmul cap_candidate_vmul same0

#axiomsClean pairedAt0

#axiomsClean pairedStage0
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
