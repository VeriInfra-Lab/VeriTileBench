import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal11 (rows : Nat) : ComputeKernel :=
  let vbitwise_and_2_ptr : RegionName := "vbitwise_and_2"
  let vbitwise_not_2_ptr : RegionName := "vbitwise_not_2"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = (~ tl.load($(vbitwise_and_2_ptr) + ((((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.int1))
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(vbitwise_not_2_ptr) + r11_z, r11_value)
  }

theorem widthOriginal11_exact : widthOriginal11 16384=original11 := rfl

def runOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal11 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vbitwise_and_2") (fit : rows≤16384) (out : rows≤b "vbitwise_not_2") :
    Safety.traceSafeList (model rest) b (widthOriginal11 rows).surfaceBody s := by
  simp [widthOriginal11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vbitwise_not_2" ∨ rows ≤ i) :
    (runOriginal11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal11]
  exact DenseRoundtrip.dense_frame rows "vbitwise_not_2" _ _ r i outside

#axiomsClean safeOriginal11
#axiomsClean frameOriginal11

def widthCandidate11 (rows : Nat) : ComputeKernel :=
  let candidate_vbitwise_and_2_ptr : RegionName := "candidate_vbitwise_and_2"
  let candidate_vbitwise_not_2_ptr : RegionName := "candidate_vbitwise_not_2"
  triton {
    r11_z = tl.arange($(rows))
    r11_value = (~ tl.load($(candidate_vbitwise_and_2_ptr) + ((((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.int1))
    r11_value = tl.broadcast_to(r11_value, [$(rows)])
    tl.store($(candidate_vbitwise_not_2_ptr) + r11_z, r11_value)
  }

theorem widthCandidate11_exact : widthCandidate11 16384=candidate11 := rfl

def runCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate11 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vbitwise_and_2") (fit : rows≤16384) (out : rows≤b "candidate_vbitwise_not_2") :
    Safety.traceSafeList (model rest) b (widthCandidate11 rows).surfaceBody s := by
  simp [widthCandidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate11 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vbitwise_not_2" ∨ rows ≤ i) :
    (runCandidate11 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate11]
  exact DenseRoundtrip.dense_frame rows "candidate_vbitwise_not_2" _ _ r i outside

#axiomsClean safeCandidate11
#axiomsClean frameCandidate11

theorem values11 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤16384)
    (same0 : ∀ off, off<16384 → s.mem "vbitwise_and_2" off=t.mem "candidate_vbitwise_and_2" off)
    (j : Fin rows) :
    (runOriginal11 rest rows s).val.mem "vbitwise_not_2" j.val =
      (runCandidate11 rest rows t).val.mem "candidate_vbitwise_not_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal11,runCandidate11]
  rw [PointwiseScratch.dense_at rows "vbitwise_not_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vbitwise_not_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values11

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written11 : RegionPair := ⟨"vbitwise_not_2","candidate_vbitwise_not_2",16384⟩

attribute [local irreducible] runOriginal11 runCandidate11 in
theorem pairedAt11 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16384) (cap_vbitwise_and_2 : 16384 ≤ limits "vbitwise_and_2") (cap_candidate_vbitwise_and_2 : 16384 ≤ limits "candidate_vbitwise_and_2") (cap_vbitwise_not_2 : 16384 ≤ limits "vbitwise_not_2") (cap_candidate_vbitwise_not_2 : 16384 ≤ limits "candidate_vbitwise_not_2") (same0 : ∀ off, off < 16384 → s.mem "vbitwise_and_2" off = t.mem "candidate_vbitwise_and_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal11 rows).surfaceBody (widthCandidate11 rows).surfaceBody
      ⟨"vbitwise_not_2","candidate_vbitwise_not_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal11 rest rows s limits cap_vbitwise_and_2 fit (fit.trans cap_vbitwise_not_2)
  have rightSafe := safeCandidate11 rest rows t limits cap_candidate_vbitwise_and_2 fit (fit.trans cap_candidate_vbitwise_not_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal11 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate11 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vbitwise_not_2" i=b.mem "candidate_vbitwise_not_2" i
    rw [ha,hb]
    exact values11 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal11 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate11 rest rows t r i outside

theorem pairedStage11 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbitwise_and_2 : 16384 ≤ limits "vbitwise_and_2") (cap_candidate_vbitwise_and_2 : 16384 ≤ limits "candidate_vbitwise_and_2") (cap_vbitwise_not_2 : 16384 ≤ limits "vbitwise_not_2") (cap_candidate_vbitwise_not_2 : 16384 ≤ limits "candidate_vbitwise_not_2") (same0 : ∀ off, off < 16384 → s.mem "vbitwise_and_2" off = t.mem "candidate_vbitwise_and_2" off) :
    ∃ a b, StageResult (model rest) limits original11.surfaceBody candidate11.surfaceBody written11 s t a b := by
  simpa only [widthOriginal11_exact,widthCandidate11_exact,written11] using
    pairedAt11 rest limits s t 16384 (Nat.le_refl _) cap_vbitwise_and_2 cap_candidate_vbitwise_and_2 cap_vbitwise_not_2 cap_candidate_vbitwise_not_2 same0

#axiomsClean pairedAt11

#axiomsClean pairedStage11
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
