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

def widthOriginal19 (rows : Nat) : ComputeKernel :=
  let vpow_1_ptr : RegionName := "vpow_1"
  let vmean_ptr : RegionName := "vmean"
  triton {
    r19_z = tl.arange($(rows))
    r19_lane = tl.arange($(256))
    r19_value = (tl.sum(tl.load($(vpow_1_ptr) + ((((r19_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r19_z[:, None] % $(128)) * $(256)) + r19_lane[None, :]), dtype=tl.float32), axis=1) / 256.0)
    r19_value = r19_value.to(tl.float32)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(vmean_ptr) + r19_z, r19_value)
  }

theorem widthOriginal19_exact : widthOriginal19 256=original19 := rfl

def runOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal19 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vpow_1") (fit : rows≤256) (out : rows≤b "vmean") :
    Safety.traceSafeList (model rest) b (widthOriginal19 rows).surfaceBody s := by
  simp [widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmean" ∨ rows ≤ i) :
    (runOriginal19 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal19]
  exact DenseRoundtrip.dense_frame rows "vmean" _ _ r i outside

#axiomsClean safeOriginal19
#axiomsClean frameOriginal19

def widthCandidate19 (rows : Nat) : ComputeKernel :=
  let candidate_vpow_1_ptr : RegionName := "candidate_vpow_1"
  let candidate_vmean_ptr : RegionName := "candidate_vmean"
  triton {
    r19_z = tl.arange($(rows))
    r19_lane = tl.arange($(256))
    r19_value = (tl.sum(tl.load($(candidate_vpow_1_ptr) + ((((r19_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r19_z[:, None] % $(128)) * $(256)) + r19_lane[None, :]), dtype=tl.float32), axis=1) / 256.0)
    r19_value = r19_value.to(tl.float32)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(candidate_vmean_ptr) + r19_z, r19_value)
  }

theorem widthCandidate19_exact : widthCandidate19 256=candidate19 := rfl

def runCandidate19 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate19 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate19 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vpow_1") (fit : rows≤256) (out : rows≤b "candidate_vmean") :
    Safety.traceSafeList (model rest) b (widthCandidate19 rows).surfaceBody s := by
  simp [widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate19 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmean" ∨ rows ≤ i) :
    (runCandidate19 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate19]
  exact DenseRoundtrip.dense_frame rows "candidate_vmean" _ _ r i outside

#axiomsClean safeCandidate19
#axiomsClean frameCandidate19

theorem values19 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<65536 → s.mem "vpow_1" off=t.mem "candidate_vpow_1" off)
    (j : Fin rows) :
    (runOriginal19 rest rows s).val.mem "vmean" j.val =
      (runCandidate19 rest rows t).val.mem "candidate_vmean" j.val := by
  have inside := j.isLt
  simp only [runOriginal19,runCandidate19]
  rw [PointwiseScratch.dense_at rows "vmean" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmean" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values19

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written19 : RegionPair := ⟨"vmean","candidate_vmean",256⟩

attribute [local irreducible] runOriginal19 runCandidate19 in
theorem pairedAt19 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vpow_1 : 65536 ≤ limits "vpow_1") (cap_candidate_vpow_1 : 65536 ≤ limits "candidate_vpow_1") (cap_vmean : 256 ≤ limits "vmean") (cap_candidate_vmean : 256 ≤ limits "candidate_vmean") (same0 : ∀ off, off < 65536 → s.mem "vpow_1" off = t.mem "candidate_vpow_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal19 rows).surfaceBody (widthCandidate19 rows).surfaceBody
      ⟨"vmean","candidate_vmean",rows⟩ s t a b := by
  have leftSafe := safeOriginal19 rest rows s limits cap_vpow_1 fit (fit.trans cap_vmean)
  have rightSafe := safeCandidate19 rest rows t limits cap_candidate_vpow_1 fit (fit.trans cap_candidate_vmean)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal19 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate19 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmean" i=b.mem "candidate_vmean" i
    rw [ha,hb]
    exact values19 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal19 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate19 rest rows t r i outside

theorem pairedStage19 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vpow_1 : 65536 ≤ limits "vpow_1") (cap_candidate_vpow_1 : 65536 ≤ limits "candidate_vpow_1") (cap_vmean : 256 ≤ limits "vmean") (cap_candidate_vmean : 256 ≤ limits "candidate_vmean") (same0 : ∀ off, off < 65536 → s.mem "vpow_1" off = t.mem "candidate_vpow_1" off) :
    ∃ a b, StageResult (model rest) limits original19.surfaceBody candidate19.surfaceBody written19 s t a b := by
  simpa only [widthOriginal19_exact,widthCandidate19_exact,written19] using
    pairedAt19 rest limits s t 256 (Nat.le_refl _) cap_vpow_1 cap_candidate_vpow_1 cap_vmean cap_candidate_vmean same0

#axiomsClean pairedAt19

#axiomsClean pairedStage19
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
