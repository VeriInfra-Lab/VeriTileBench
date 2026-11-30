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

def widthOriginal154 (rows : Nat) : ComputeKernel :=
  let vmul_42_ptr : RegionName := "vmul_42"
  let vdiv_1_ptr : RegionName := "vdiv_1"
  triton {
    r154_z = tl.arange($(rows))
    r154_value = (tl.load($(vmul_42_ptr) + ((((r154_z / $(32768)) % $(2)) * $(128)) + ((r154_z / $(256)) % $(128))), dtype=tl.float32) / 256.0)
    r154_value = r154_value.to(tl.float32)
    r154_value = tl.broadcast_to(r154_value, [$(rows)])
    tl.store($(vdiv_1_ptr) + r154_z, r154_value)
  }

theorem widthOriginal154_exact : widthOriginal154 65536=original154 := rfl

def runOriginal154 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal154 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal154,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal154 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vmul_42") (fit : rows≤65536) (out : rows≤b "vdiv_1") :
    Safety.traceSafeList (model rest) b (widthOriginal154 rows).surfaceBody s := by
  simp [widthOriginal154,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal154 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vdiv_1" ∨ rows ≤ i) :
    (runOriginal154 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal154]
  exact DenseRoundtrip.dense_frame rows "vdiv_1" _ _ r i outside

#axiomsClean safeOriginal154
#axiomsClean frameOriginal154

def widthCandidate154 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_42_ptr : RegionName := "candidate_vmul_42"
  let candidate_vdiv_1_ptr : RegionName := "candidate_vdiv_1"
  triton {
    r154_z = tl.arange($(rows))
    r154_value = (tl.load($(candidate_vmul_42_ptr) + ((((r154_z / $(32768)) % $(2)) * $(128)) + ((r154_z / $(256)) % $(128))), dtype=tl.float32) / 256.0)
    r154_value = r154_value.to(tl.float32)
    r154_value = tl.broadcast_to(r154_value, [$(rows)])
    tl.store($(candidate_vdiv_1_ptr) + r154_z, r154_value)
  }

theorem widthCandidate154_exact : widthCandidate154 65536=candidate154 := rfl

def runCandidate154 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate154 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate154,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate154 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "candidate_vmul_42") (fit : rows≤65536) (out : rows≤b "candidate_vdiv_1") :
    Safety.traceSafeList (model rest) b (widthCandidate154 rows).surfaceBody s := by
  simp [widthCandidate154,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate154 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vdiv_1" ∨ rows ≤ i) :
    (runCandidate154 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate154]
  exact DenseRoundtrip.dense_frame rows "candidate_vdiv_1" _ _ r i outside

#axiomsClean safeCandidate154
#axiomsClean frameCandidate154

theorem values154 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<256 → s.mem "vmul_42" off=t.mem "candidate_vmul_42" off)
    (j : Fin rows) :
    (runOriginal154 rest rows s).val.mem "vdiv_1" j.val =
      (runCandidate154 rest rows t).val.mem "candidate_vdiv_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal154,runCandidate154]
  rw [PointwiseScratch.dense_at rows "vdiv_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vdiv_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values154

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written154 : RegionPair := ⟨"vdiv_1","candidate_vdiv_1",65536⟩

attribute [local irreducible] runOriginal154 runCandidate154 in
theorem pairedAt154 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_42 : 256 ≤ limits "vmul_42") (cap_candidate_vmul_42 : 256 ≤ limits "candidate_vmul_42") (cap_vdiv_1 : 65536 ≤ limits "vdiv_1") (cap_candidate_vdiv_1 : 65536 ≤ limits "candidate_vdiv_1") (same0 : ∀ off, off < 256 → s.mem "vmul_42" off = t.mem "candidate_vmul_42" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal154 rows).surfaceBody (widthCandidate154 rows).surfaceBody
      ⟨"vdiv_1","candidate_vdiv_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal154 rest rows s limits cap_vmul_42 fit (fit.trans cap_vdiv_1)
  have rightSafe := safeCandidate154 rest rows t limits cap_candidate_vmul_42 fit (fit.trans cap_candidate_vdiv_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal154 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate154 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vdiv_1" i=b.mem "candidate_vdiv_1" i
    rw [ha,hb]
    exact values154 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal154 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate154 rest rows t r i outside

theorem pairedStage154 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_42 : 256 ≤ limits "vmul_42") (cap_candidate_vmul_42 : 256 ≤ limits "candidate_vmul_42") (cap_vdiv_1 : 65536 ≤ limits "vdiv_1") (cap_candidate_vdiv_1 : 65536 ≤ limits "candidate_vdiv_1") (same0 : ∀ off, off < 256 → s.mem "vmul_42" off = t.mem "candidate_vmul_42" off) :
    ∃ a b, StageResult (model rest) limits original154.surfaceBody candidate154.surfaceBody written154 s t a b := by
  simpa only [widthOriginal154_exact,widthCandidate154_exact,written154] using
    pairedAt154 rest limits s t 65536 (Nat.le_refl _) cap_vmul_42 cap_candidate_vmul_42 cap_vdiv_1 cap_candidate_vdiv_1 same0

#axiomsClean pairedAt154

#axiomsClean pairedStage154
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
