import bench.pretrain_kernels.tasks.local_fused_hc_head_dfn.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal17 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vmm_1_ptr : RegionName := "vmm_1"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vmm_1_ptr) + ((((z / $(8192)) % $(4)) * $(8192)) + (z % $(8192))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthOriginal17_exact : widthOriginal17 32768=original17 := rfl

def runOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "vmm_1") (fit : rows≤32768) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthOriginal17 rows).surfaceBody s := by
  simp [widthOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runOriginal17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal17]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeOriginal17
#axiomsClean frameOriginal17

def widthCandidate17 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vmm_1_ptr) + ((((z / $(8192)) % $(4)) * $(8192)) + (z % $(8192))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate17_exact : widthCandidate17 32768=candidate17 := rfl

def runCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "candidate_vmm_1") (fit : rows≤32768) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate17 rows).surfaceBody s := by
  simp [widthCandidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runCandidate17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate17]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeCandidate17
#axiomsClean frameCandidate17

theorem values17 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤32768)
    (same0 : ∀ off, off<32768 → s.mem "vmm_1" off=t.mem "candidate_vmm_1" off)
    (j : Fin rows) :
    (runOriginal17 rest rows s).val.mem "out" j.val =
      (runCandidate17 rest rows t).val.mem "out" j.val := by
  have inside := j.isLt
  simp only [runOriginal17,runCandidate17]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ inside,
      PointwiseScratch.dense_at rows "out" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values17

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written17 : RegionPair := ⟨"out","out",32768⟩

attribute [local irreducible] runOriginal17 runCandidate17 in
theorem pairedAt17 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32768) (cap_vmm_1 : 32768 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 32768 ≤ limits "candidate_vmm_1") (cap_out : 32768 ≤ limits "out") (same0 : ∀ off, off < 32768 → s.mem "vmm_1" off = t.mem "candidate_vmm_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal17 rows).surfaceBody (widthCandidate17 rows).surfaceBody
      ⟨"out","out",rows⟩ s t a b := by
  have leftSafe := safeOriginal17 rest rows s limits cap_vmm_1 fit (fit.trans cap_out)
  have rightSafe := safeCandidate17 rest rows t limits cap_candidate_vmm_1 fit (fit.trans cap_out)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal17 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate17 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "out" i=b.mem "out" i
    rw [ha,hb]
    exact values17 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal17 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate17 rest rows t r i outside

theorem pairedStage17 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_1 : 32768 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 32768 ≤ limits "candidate_vmm_1") (cap_out : 32768 ≤ limits "out") (same0 : ∀ off, off < 32768 → s.mem "vmm_1" off = t.mem "candidate_vmm_1" off) :
    ∃ a b, StageResult (model rest) limits original17.surfaceBody candidate17.surfaceBody written17 s t a b := by
  simpa only [widthOriginal17_exact,widthCandidate17_exact,written17] using
    pairedAt17 rest limits s t 32768 (Nat.le_refl _) cap_vmm_1 cap_candidate_vmm_1 cap_out same0

#axiomsClean pairedAt17

#axiomsClean pairedStage17
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDfn
