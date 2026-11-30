import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal18 (rows : Nat) : ComputeKernel :=
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vpow_1_ptr : RegionName := "vpow_1"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = ((tl.load($(vto_copy_17_ptr) + ((((r18_z / $(32768)) % $(2)) * $(32768)) + (((r18_z / $(256)) % $(128)) * $(256)) + (r18_z % $(256))), dtype=tl.float32)) * (tl.load($(vto_copy_17_ptr) + ((((r18_z / $(32768)) % $(2)) * $(32768)) + (((r18_z / $(256)) % $(128)) * $(256)) + (r18_z % $(256))), dtype=tl.float32)))
    r18_value = r18_value.to(tl.float32)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(vpow_1_ptr) + r18_z, r18_value)
  }

theorem widthOriginal18_exact : widthOriginal18 65536=original18 := rfl

def runOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal18 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vto_copy_17") (fit : rows≤65536) (out : rows≤b "vpow_1") :
    Safety.traceSafeList (model rest) b (widthOriginal18 rows).surfaceBody s := by
  simp [widthOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal18 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vpow_1" ∨ rows ≤ i) :
    (runOriginal18 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal18]
  exact DenseRoundtrip.dense_frame rows "vpow_1" _ _ r i outside

#axiomsClean safeOriginal18
#axiomsClean frameOriginal18

def widthCandidate18 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_17_ptr : RegionName := "candidate_vto_copy_17"
  let candidate_vpow_1_ptr : RegionName := "candidate_vpow_1"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = ((tl.load($(candidate_vto_copy_17_ptr) + ((((r18_z / $(32768)) % $(2)) * $(32768)) + (((r18_z / $(256)) % $(128)) * $(256)) + (r18_z % $(256))), dtype=tl.float32)) * (tl.load($(candidate_vto_copy_17_ptr) + ((((r18_z / $(32768)) % $(2)) * $(32768)) + (((r18_z / $(256)) % $(128)) * $(256)) + (r18_z % $(256))), dtype=tl.float32)))
    r18_value = r18_value.to(tl.float32)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(candidate_vpow_1_ptr) + r18_z, r18_value)
  }

theorem widthCandidate18_exact : widthCandidate18 65536=candidate18 := rfl

def runCandidate18 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate18 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate18 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vto_copy_17") (fit : rows≤65536) (out : rows≤b "candidate_vpow_1") :
    Safety.traceSafeList (model rest) b (widthCandidate18 rows).surfaceBody s := by
  simp [widthCandidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate18 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vpow_1" ∨ rows ≤ i) :
    (runCandidate18 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate18]
  exact DenseRoundtrip.dense_frame rows "candidate_vpow_1" _ _ r i outside

#axiomsClean safeCandidate18
#axiomsClean frameCandidate18

theorem values18 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_17" off=t.mem "candidate_vto_copy_17" off)
    (j : Fin rows) :
    (runOriginal18 rest rows s).val.mem "vpow_1" j.val =
      (runCandidate18 rest rows t).val.mem "candidate_vpow_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal18,runCandidate18]
  rw [PointwiseScratch.dense_at rows "vpow_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vpow_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values18

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written18 : RegionPair := ⟨"vpow_1","candidate_vpow_1",65536⟩

attribute [local irreducible] runOriginal18 runCandidate18 in
theorem pairedAt18 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_17 : 65536 ≤ limits "vto_copy_17") (cap_candidate_vto_copy_17 : 65536 ≤ limits "candidate_vto_copy_17") (cap_vpow_1 : 65536 ≤ limits "vpow_1") (cap_candidate_vpow_1 : 65536 ≤ limits "candidate_vpow_1") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_17" off = t.mem "candidate_vto_copy_17" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal18 rows).surfaceBody (widthCandidate18 rows).surfaceBody
      ⟨"vpow_1","candidate_vpow_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal18 rest rows s limits cap_vto_copy_17 fit (fit.trans cap_vpow_1)
  have rightSafe := safeCandidate18 rest rows t limits cap_candidate_vto_copy_17 fit (fit.trans cap_candidate_vpow_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal18 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate18 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vpow_1" i=b.mem "candidate_vpow_1" i
    rw [ha,hb]
    exact values18 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal18 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate18 rest rows t r i outside

theorem pairedStage18 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_17 : 65536 ≤ limits "vto_copy_17") (cap_candidate_vto_copy_17 : 65536 ≤ limits "candidate_vto_copy_17") (cap_vpow_1 : 65536 ≤ limits "vpow_1") (cap_candidate_vpow_1 : 65536 ≤ limits "candidate_vpow_1") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_17" off = t.mem "candidate_vto_copy_17" off) :
    ∃ a b, StageResult (model rest) limits original18.surfaceBody candidate18.surfaceBody written18 s t a b := by
  simpa only [widthOriginal18_exact,widthCandidate18_exact,written18] using
    pairedAt18 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_17 cap_candidate_vto_copy_17 cap_vpow_1 cap_candidate_vpow_1 same0

#axiomsClean pairedAt18

#axiomsClean pairedStage18
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
