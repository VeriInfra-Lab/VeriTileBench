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

def widthOriginal58 (rows : Nat) : ComputeKernel :=
  let vadd_6_ptr : RegionName := "vadd_6"
  let vsub_2_ptr : RegionName := "vsub_2"
  triton {
    r58_z = tl.arange($(rows))
    r58_value = (tl.load($(vadd_6_ptr) + r58_z, dtype=tl.int64) - tl.full([], $(128), dtype=tl.int64))
    r58_value = tl.broadcast_to(r58_value, [$(rows)])
    tl.store($(vsub_2_ptr) + r58_z, r58_value)
  }

theorem widthOriginal58_exact : widthOriginal58 128=original58 := rfl

def runOriginal58 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal58 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal58,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal58 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 128≤b "vadd_6") (fit : rows≤128) (out : rows≤b "vsub_2") :
    Safety.traceSafeList (model rest) b (widthOriginal58 rows).surfaceBody s := by
  simp [widthOriginal58,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal58 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsub_2" ∨ rows ≤ i) :
    (runOriginal58 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal58]
  exact DenseRoundtrip.dense_frame rows "vsub_2" _ _ r i outside

#axiomsClean safeOriginal58
#axiomsClean frameOriginal58

def widthCandidate58 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  let candidate_vsub_2_ptr : RegionName := "candidate_vsub_2"
  triton {
    r58_z = tl.arange($(rows))
    r58_value = (tl.load($(candidate_vadd_6_ptr) + r58_z, dtype=tl.int64) - tl.full([], $(128), dtype=tl.int64))
    r58_value = tl.broadcast_to(r58_value, [$(rows)])
    tl.store($(candidate_vsub_2_ptr) + r58_z, r58_value)
  }

theorem widthCandidate58_exact : widthCandidate58 128=candidate58 := rfl

def runCandidate58 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate58 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate58,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate58 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 128≤b "candidate_vadd_6") (fit : rows≤128) (out : rows≤b "candidate_vsub_2") :
    Safety.traceSafeList (model rest) b (widthCandidate58 rows).surfaceBody s := by
  simp [widthCandidate58,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate58 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsub_2" ∨ rows ≤ i) :
    (runCandidate58 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate58]
  exact DenseRoundtrip.dense_frame rows "candidate_vsub_2" _ _ r i outside

#axiomsClean safeCandidate58
#axiomsClean frameCandidate58

theorem values58 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤128)
    (same0 : ∀ off, off<128 → s.mem "vadd_6" off=t.mem "candidate_vadd_6" off)
    (j : Fin rows) :
    (runOriginal58 rest rows s).val.mem "vsub_2" j.val =
      (runCandidate58 rest rows t).val.mem "candidate_vsub_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal58,runCandidate58]
  rw [PointwiseScratch.dense_at rows "vsub_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsub_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values58

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written58 : RegionPair := ⟨"vsub_2","candidate_vsub_2",128⟩

attribute [local irreducible] runOriginal58 runCandidate58 in
theorem pairedAt58 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 128) (cap_vadd_6 : 128 ≤ limits "vadd_6") (cap_candidate_vadd_6 : 128 ≤ limits "candidate_vadd_6") (cap_vsub_2 : 128 ≤ limits "vsub_2") (cap_candidate_vsub_2 : 128 ≤ limits "candidate_vsub_2") (same0 : ∀ off, off < 128 → s.mem "vadd_6" off = t.mem "candidate_vadd_6" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal58 rows).surfaceBody (widthCandidate58 rows).surfaceBody
      ⟨"vsub_2","candidate_vsub_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal58 rest rows s limits cap_vadd_6 fit (fit.trans cap_vsub_2)
  have rightSafe := safeCandidate58 rest rows t limits cap_candidate_vadd_6 fit (fit.trans cap_candidate_vsub_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal58 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate58 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsub_2" i=b.mem "candidate_vsub_2" i
    rw [ha,hb]
    exact values58 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal58 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate58 rest rows t r i outside

theorem pairedStage58 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_6 : 128 ≤ limits "vadd_6") (cap_candidate_vadd_6 : 128 ≤ limits "candidate_vadd_6") (cap_vsub_2 : 128 ≤ limits "vsub_2") (cap_candidate_vsub_2 : 128 ≤ limits "candidate_vsub_2") (same0 : ∀ off, off < 128 → s.mem "vadd_6" off = t.mem "candidate_vadd_6" off) :
    ∃ a b, StageResult (model rest) limits original58.surfaceBody candidate58.surfaceBody written58 s t a b := by
  simpa only [widthOriginal58_exact,widthCandidate58_exact,written58] using
    pairedAt58 rest limits s t 128 (Nat.le_refl _) cap_vadd_6 cap_candidate_vadd_6 cap_vsub_2 cap_candidate_vsub_2 same0

#axiomsClean pairedAt58

#axiomsClean pairedStage58
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
