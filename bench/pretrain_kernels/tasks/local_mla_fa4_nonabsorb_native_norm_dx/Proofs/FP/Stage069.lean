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

def widthOriginal69 (rows : Nat) : ComputeKernel :=
  let vsub_3_ptr : RegionName := "vsub_3"
  let vgt_1_ptr : RegionName := "vgt_1"
  triton {
    r69_z = tl.arange($(rows))
    r69_value = (tl.cast((r69_z % $(128)), tl.int64) > tl.load($(vsub_3_ptr) + ((r69_z / $(128)) % $(128)), dtype=tl.int64))
    r69_value = tl.broadcast_to(r69_value, [$(rows)])
    tl.store($(vgt_1_ptr) + r69_z, r69_value)
  }

theorem widthOriginal69_exact : widthOriginal69 16384=original69 := rfl

def runOriginal69 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal69 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal69,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal69 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 128≤b "vsub_3") (fit : rows≤16384) (out : rows≤b "vgt_1") :
    Safety.traceSafeList (model rest) b (widthOriginal69 rows).surfaceBody s := by
  simp [widthOriginal69,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal69 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vgt_1" ∨ rows ≤ i) :
    (runOriginal69 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal69]
  exact DenseRoundtrip.dense_frame rows "vgt_1" _ _ r i outside

#axiomsClean safeOriginal69
#axiomsClean frameOriginal69

def widthCandidate69 (rows : Nat) : ComputeKernel :=
  let candidate_vsub_3_ptr : RegionName := "candidate_vsub_3"
  let candidate_vgt_1_ptr : RegionName := "candidate_vgt_1"
  triton {
    r69_z = tl.arange($(rows))
    r69_value = (tl.cast((r69_z % $(128)), tl.int64) > tl.load($(candidate_vsub_3_ptr) + ((r69_z / $(128)) % $(128)), dtype=tl.int64))
    r69_value = tl.broadcast_to(r69_value, [$(rows)])
    tl.store($(candidate_vgt_1_ptr) + r69_z, r69_value)
  }

theorem widthCandidate69_exact : widthCandidate69 16384=candidate69 := rfl

def runCandidate69 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate69 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate69,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate69 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 128≤b "candidate_vsub_3") (fit : rows≤16384) (out : rows≤b "candidate_vgt_1") :
    Safety.traceSafeList (model rest) b (widthCandidate69 rows).surfaceBody s := by
  simp [widthCandidate69,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate69 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vgt_1" ∨ rows ≤ i) :
    (runCandidate69 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate69]
  exact DenseRoundtrip.dense_frame rows "candidate_vgt_1" _ _ r i outside

#axiomsClean safeCandidate69
#axiomsClean frameCandidate69

theorem values69 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤16384)
    (same0 : ∀ off, off<128 → s.mem "vsub_3" off=t.mem "candidate_vsub_3" off)
    (j : Fin rows) :
    (runOriginal69 rest rows s).val.mem "vgt_1" j.val =
      (runCandidate69 rest rows t).val.mem "candidate_vgt_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal69,runCandidate69]
  rw [PointwiseScratch.dense_at rows "vgt_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vgt_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values69

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written69 : RegionPair := ⟨"vgt_1","candidate_vgt_1",16384⟩

attribute [local irreducible] runOriginal69 runCandidate69 in
theorem pairedAt69 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16384) (cap_vsub_3 : 128 ≤ limits "vsub_3") (cap_candidate_vsub_3 : 128 ≤ limits "candidate_vsub_3") (cap_vgt_1 : 16384 ≤ limits "vgt_1") (cap_candidate_vgt_1 : 16384 ≤ limits "candidate_vgt_1") (same0 : ∀ off, off < 128 → s.mem "vsub_3" off = t.mem "candidate_vsub_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal69 rows).surfaceBody (widthCandidate69 rows).surfaceBody
      ⟨"vgt_1","candidate_vgt_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal69 rest rows s limits cap_vsub_3 fit (fit.trans cap_vgt_1)
  have rightSafe := safeCandidate69 rest rows t limits cap_candidate_vsub_3 fit (fit.trans cap_candidate_vgt_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal69 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate69 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vgt_1" i=b.mem "candidate_vgt_1" i
    rw [ha,hb]
    exact values69 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal69 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate69 rest rows t r i outside

theorem pairedStage69 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsub_3 : 128 ≤ limits "vsub_3") (cap_candidate_vsub_3 : 128 ≤ limits "candidate_vsub_3") (cap_vgt_1 : 16384 ≤ limits "vgt_1") (cap_candidate_vgt_1 : 16384 ≤ limits "candidate_vgt_1") (same0 : ∀ off, off < 128 → s.mem "vsub_3" off = t.mem "candidate_vsub_3" off) :
    ∃ a b, StageResult (model rest) limits original69.surfaceBody candidate69.surfaceBody written69 s t a b := by
  simpa only [widthOriginal69_exact,widthCandidate69_exact,written69] using
    pairedAt69 rest limits s t 16384 (Nat.le_refl _) cap_vsub_3 cap_candidate_vsub_3 cap_vgt_1 cap_candidate_vgt_1 same0

#axiomsClean pairedAt69

#axiomsClean pairedStage69
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
