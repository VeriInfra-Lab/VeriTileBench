import bench.pretrain_kernels.tasks.local_fused_hc_head_dscale.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal16 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vsum_3_ptr : RegionName := "vsum_3"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vsum_3_ptr) + $(0), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthOriginal16_exact : widthOriginal16 1=original16 := rfl

def runOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1≤b "vsum_3") (fit : rows≤1) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthOriginal16 rows).surfaceBody s := by
  simp [widthOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runOriginal16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal16]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeOriginal16
#axiomsClean frameOriginal16

def widthCandidate16 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vsum_3_ptr) + $(0), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate16_exact : widthCandidate16 1=candidate16 := rfl

def runCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 1≤b "candidate_vsum_3") (fit : rows≤1) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate16 rows).surfaceBody s := by
  simp [widthCandidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runCandidate16 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate16]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeCandidate16
#axiomsClean frameCandidate16

theorem values16 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤1)
    (same0 : ∀ off, off<1 → s.mem "vsum_3" off=t.mem "candidate_vsum_3" off)
    (j : Fin rows) :
    (runOriginal16 rest rows s).val.mem "out" j.val =
      (runCandidate16 rest rows t).val.mem "out" j.val := by
  have inside := j.isLt
  simp only [runOriginal16,runCandidate16]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ inside,
      PointwiseScratch.dense_at rows "out" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values16

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written16 : RegionPair := ⟨"out","out",1⟩

attribute [local irreducible] runOriginal16 runCandidate16 in
theorem pairedAt16 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 1) (cap_vsum_3 : 1 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 1 ≤ limits "candidate_vsum_3") (cap_out : 1 ≤ limits "out") (same0 : ∀ off, off < 1 → s.mem "vsum_3" off = t.mem "candidate_vsum_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal16 rows).surfaceBody (widthCandidate16 rows).surfaceBody
      ⟨"out","out",rows⟩ s t a b := by
  have leftSafe := safeOriginal16 rest rows s limits cap_vsum_3 fit (fit.trans cap_out)
  have rightSafe := safeCandidate16 rest rows t limits cap_candidate_vsum_3 fit (fit.trans cap_out)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal16 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate16 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "out" i=b.mem "out" i
    rw [ha,hb]
    exact values16 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal16 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate16 rest rows t r i outside

theorem pairedStage16 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_3 : 1 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 1 ≤ limits "candidate_vsum_3") (cap_out : 1 ≤ limits "out") (same0 : ∀ off, off < 1 → s.mem "vsum_3" off = t.mem "candidate_vsum_3" off) :
    ∃ a b, StageResult (model rest) limits original16.surfaceBody candidate16.surfaceBody written16 s t a b := by
  simpa only [widthOriginal16_exact,widthCandidate16_exact,written16] using
    pairedAt16 rest limits s t 1 (Nat.le_refl _) cap_vsum_3 cap_candidate_vsum_3 cap_out same0

#axiomsClean pairedAt16

#axiomsClean pairedStage16
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDscale
