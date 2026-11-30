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

def widthOriginal103 (rows : Nat) : ComputeKernel :=
  let vadd_9_ptr : RegionName := "vadd_9"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r103_z = tl.arange($(rows))
    r103_lane = tl.arange($(8))
    r103_value = tl.sum(tl.load($(vadd_9_ptr) + ((((r103_z[:, None] / $(64)) % $(256)) * $(1536)) + (r103_lane[None, :] * $(192)) + (r103_z[:, None] % $(64)) + $(128)), dtype=tl.bfloat16), axis=1)
    r103_value = r103_value.to(tl.bfloat16)
    r103_value = tl.broadcast_to(r103_value, [$(rows)])
    tl.store($(vsum_1_ptr) + r103_z, r103_value)
  }

theorem widthOriginal103_exact : widthOriginal103 16384=original103 := rfl

def runOriginal103 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal103 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal103,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums]
  rfl

theorem safeOriginal103 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vadd_9") (fit : rows≤16384) (out : rows≤b "vsum_1") :
    Safety.traceSafeList (model rest) b (widthOriginal103 rows).surfaceBody s := by
  simp [widthOriginal103,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

theorem frameOriginal103 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsum_1" ∨ rows ≤ i) :
    (runOriginal103 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal103]
  exact DenseRoundtrip.dense_frame rows "vsum_1" _ _ r i outside

#axiomsClean safeOriginal103
#axiomsClean frameOriginal103

def widthCandidate103 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_9_ptr : RegionName := "candidate_vadd_9"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r103_z = tl.arange($(rows))
    r103_lane = tl.arange($(8))
    r103_value = tl.sum(tl.load($(candidate_vadd_9_ptr) + ((((r103_z[:, None] / $(64)) % $(256)) * $(1536)) + (r103_lane[None, :] * $(192)) + (r103_z[:, None] % $(64)) + $(128)), dtype=tl.bfloat16), axis=1)
    r103_value = r103_value.to(tl.bfloat16)
    r103_value = tl.broadcast_to(r103_value, [$(rows)])
    tl.store($(candidate_vsum_1_ptr) + r103_z, r103_value)
  }

theorem widthCandidate103_exact : widthCandidate103 16384=candidate103 := rfl

def runCandidate103 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate103 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate103,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums]
  rfl

theorem safeCandidate103 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vadd_9") (fit : rows≤16384) (out : rows≤b "candidate_vsum_1") :
    Safety.traceSafeList (model rest) b (widthCandidate103 rows).surfaceBody s := by
  simp [widthCandidate103,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,model,VeriTile.Triton.FP.FA4Shape.withBf16Sums,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

theorem frameCandidate103 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_1" ∨ rows ≤ i) :
    (runCandidate103 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate103]
  exact DenseRoundtrip.dense_frame rows "candidate_vsum_1" _ _ r i outside

#axiomsClean safeCandidate103
#axiomsClean frameCandidate103

theorem values103 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤16384)
    (same0 : ∀ off, off<393216 → s.mem "vadd_9" off=t.mem "candidate_vadd_9" off)
    (j : Fin rows) :
    (runOriginal103 rest rows s).val.mem "vsum_1" j.val =
      (runCandidate103 rest rows t).val.mem "candidate_vsum_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal103,runCandidate103]
  rw [PointwiseScratch.dense_at rows "vsum_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsum_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values103

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written103 : RegionPair := ⟨"vsum_1","candidate_vsum_1",16384⟩

attribute [local irreducible] runOriginal103 runCandidate103 in
theorem pairedAt103 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16384) (cap_vadd_9 : 393216 ≤ limits "vadd_9") (cap_candidate_vadd_9 : 393216 ≤ limits "candidate_vadd_9") (cap_vsum_1 : 16384 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 16384 ≤ limits "candidate_vsum_1") (same0 : ∀ off, off < 393216 → s.mem "vadd_9" off = t.mem "candidate_vadd_9" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal103 rows).surfaceBody (widthCandidate103 rows).surfaceBody
      ⟨"vsum_1","candidate_vsum_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal103 rest rows s limits cap_vadd_9 fit (fit.trans cap_vsum_1)
  have rightSafe := safeCandidate103 rest rows t limits cap_candidate_vadd_9 fit (fit.trans cap_candidate_vsum_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal103 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate103 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsum_1" i=b.mem "candidate_vsum_1" i
    rw [ha,hb]
    exact values103 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal103 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate103 rest rows t r i outside

theorem pairedStage103 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_9 : 393216 ≤ limits "vadd_9") (cap_candidate_vadd_9 : 393216 ≤ limits "candidate_vadd_9") (cap_vsum_1 : 16384 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 16384 ≤ limits "candidate_vsum_1") (same0 : ∀ off, off < 393216 → s.mem "vadd_9" off = t.mem "candidate_vadd_9" off) :
    ∃ a b, StageResult (model rest) limits original103.surfaceBody candidate103.surfaceBody written103 s t a b := by
  simpa only [widthOriginal103_exact,widthCandidate103_exact,written103] using
    pairedAt103 rest limits s t 16384 (Nat.le_refl _) cap_vadd_9 cap_candidate_vadd_9 cap_vsum_1 cap_candidate_vsum_1 same0

#axiomsClean pairedAt103

#axiomsClean pairedStage103
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
