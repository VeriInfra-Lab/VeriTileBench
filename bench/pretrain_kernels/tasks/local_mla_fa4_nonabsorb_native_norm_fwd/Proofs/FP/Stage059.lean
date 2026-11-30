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

def widthOriginal59 (rows : Nat) : ComputeKernel :=
  let vsub_2_ptr : RegionName := "vsub_2"
  let vgt_ptr : RegionName := "vgt"
  triton {
    r59_z = tl.arange($(rows))
    r59_value = (tl.cast((r59_z % $(128)), tl.int64) > tl.load($(vsub_2_ptr) + ((r59_z / $(128)) % $(128)), dtype=tl.int64))
    r59_value = tl.broadcast_to(r59_value, [$(rows)])
    tl.store($(vgt_ptr) + r59_z, r59_value)
  }

theorem widthOriginal59_exact : widthOriginal59 16384=original59 := rfl

def runOriginal59 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal59 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal59,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal59 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 128≤b "vsub_2") (fit : rows≤16384) (out : rows≤b "vgt") :
    Safety.traceSafeList (model rest) b (widthOriginal59 rows).surfaceBody s := by
  simp [widthOriginal59,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal59 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vgt" ∨ rows ≤ i) :
    (runOriginal59 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal59]
  exact DenseRoundtrip.dense_frame rows "vgt" _ _ r i outside

#axiomsClean safeOriginal59
#axiomsClean frameOriginal59

def widthCandidate59 (rows : Nat) : ComputeKernel :=
  let candidate_vsub_2_ptr : RegionName := "candidate_vsub_2"
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  triton {
    r59_z = tl.arange($(rows))
    r59_value = (tl.cast((r59_z % $(128)), tl.int64) > tl.load($(candidate_vsub_2_ptr) + ((r59_z / $(128)) % $(128)), dtype=tl.int64))
    r59_value = tl.broadcast_to(r59_value, [$(rows)])
    tl.store($(candidate_vgt_ptr) + r59_z, r59_value)
  }

theorem widthCandidate59_exact : widthCandidate59 16384=candidate59 := rfl

def runCandidate59 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate59 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate59,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate59 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 128≤b "candidate_vsub_2") (fit : rows≤16384) (out : rows≤b "candidate_vgt") :
    Safety.traceSafeList (model rest) b (widthCandidate59 rows).surfaceBody s := by
  simp [widthCandidate59,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate59 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vgt" ∨ rows ≤ i) :
    (runCandidate59 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate59]
  exact DenseRoundtrip.dense_frame rows "candidate_vgt" _ _ r i outside

#axiomsClean safeCandidate59
#axiomsClean frameCandidate59

theorem values59 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤16384)
    (same0 : ∀ off, off<128 → s.mem "vsub_2" off=t.mem "candidate_vsub_2" off)
    (j : Fin rows) :
    (runOriginal59 rest rows s).val.mem "vgt" j.val =
      (runCandidate59 rest rows t).val.mem "candidate_vgt" j.val := by
  have inside := j.isLt
  simp only [runOriginal59,runCandidate59]
  rw [PointwiseScratch.dense_at rows "vgt" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vgt" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values59

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written59 : RegionPair := ⟨"vgt","candidate_vgt",16384⟩

attribute [local irreducible] runOriginal59 runCandidate59 in
theorem pairedAt59 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16384) (cap_vsub_2 : 128 ≤ limits "vsub_2") (cap_candidate_vsub_2 : 128 ≤ limits "candidate_vsub_2") (cap_vgt : 16384 ≤ limits "vgt") (cap_candidate_vgt : 16384 ≤ limits "candidate_vgt") (same0 : ∀ off, off < 128 → s.mem "vsub_2" off = t.mem "candidate_vsub_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal59 rows).surfaceBody (widthCandidate59 rows).surfaceBody
      ⟨"vgt","candidate_vgt",rows⟩ s t a b := by
  have leftSafe := safeOriginal59 rest rows s limits cap_vsub_2 fit (fit.trans cap_vgt)
  have rightSafe := safeCandidate59 rest rows t limits cap_candidate_vsub_2 fit (fit.trans cap_candidate_vgt)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal59 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate59 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vgt" i=b.mem "candidate_vgt" i
    rw [ha,hb]
    exact values59 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal59 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate59 rest rows t r i outside

theorem pairedStage59 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsub_2 : 128 ≤ limits "vsub_2") (cap_candidate_vsub_2 : 128 ≤ limits "candidate_vsub_2") (cap_vgt : 16384 ≤ limits "vgt") (cap_candidate_vgt : 16384 ≤ limits "candidate_vgt") (same0 : ∀ off, off < 128 → s.mem "vsub_2" off = t.mem "candidate_vsub_2" off) :
    ∃ a b, StageResult (model rest) limits original59.surfaceBody candidate59.surfaceBody written59 s t a b := by
  simpa only [widthOriginal59_exact,widthCandidate59_exact,written59] using
    pairedAt59 rest limits s t 16384 (Nat.le_refl _) cap_vsub_2 cap_candidate_vsub_2 cap_vgt cap_candidate_vgt same0

#axiomsClean pairedAt59

#axiomsClean pairedStage59
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
