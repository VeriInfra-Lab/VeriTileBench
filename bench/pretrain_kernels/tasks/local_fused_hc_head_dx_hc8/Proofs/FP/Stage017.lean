import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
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
  let vmm_ptr : RegionName := "vmm"
  let vmul_5_ptr : RegionName := "vmul_5"
  let vmul_6_ptr : RegionName := "vmul_6"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = (tl.load($(vmul_5_ptr) + ((((r17_z / $(32768)) % $(2)) * $(32768)) + (((r17_z / $(8)) % $(4096)) * $(8)) + (r17_z % $(8))), dtype=tl.float32) * tl.load($(vmm_ptr) + ((((r17_z / $(32768)) % $(2)) * $(32768)) + (((r17_z / $(8)) % $(4096)) * $(8)) + (r17_z % $(8))), dtype=tl.float32))
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(vmul_6_ptr) + r17_z, r17_value)
  }

theorem widthOriginal17_exact : widthOriginal17 65536=original17 := rfl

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
    (lower0 : 65536≤b "vmul_5") (lower1 : 65536≤b "vmm") (fit : rows≤65536) (out : rows≤b "vmul_6") :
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_6" ∨ rows ≤ i) :
    (runOriginal17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal17]
  exact DenseRoundtrip.dense_frame rows "vmul_6" _ _ r i outside

#axiomsClean safeOriginal17
#axiomsClean frameOriginal17

def widthCandidate17 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = (tl.load($(candidate_vmul_5_ptr) + ((((r17_z / $(32768)) % $(2)) * $(32768)) + (((r17_z / $(8)) % $(4096)) * $(8)) + (r17_z % $(8))), dtype=tl.float32) * tl.load($(candidate_vmm_ptr) + ((((r17_z / $(32768)) % $(2)) * $(32768)) + (((r17_z / $(8)) % $(4096)) * $(8)) + (r17_z % $(8))), dtype=tl.float32))
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(candidate_vmul_6_ptr) + r17_z, r17_value)
  }

theorem widthCandidate17_exact : widthCandidate17 65536=candidate17 := rfl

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
    (lower0 : 65536≤b "candidate_vmul_5") (lower1 : 65536≤b "candidate_vmm") (fit : rows≤65536) (out : rows≤b "candidate_vmul_6") :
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate17 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_6" ∨ rows ≤ i) :
    (runCandidate17 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate17]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_6" _ _ r i outside

#axiomsClean safeCandidate17
#axiomsClean frameCandidate17

theorem values17 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_5" off=t.mem "candidate_vmul_5" off) (same1 : ∀ off, off<65536 → s.mem "vmm" off=t.mem "candidate_vmm" off)
    (j : Fin rows) :
    (runOriginal17 rest rows s).val.mem "vmul_6" j.val =
      (runCandidate17 rest rows t).val.mem "candidate_vmul_6" j.val := by
  have inside := j.isLt
  simp only [runOriginal17,runCandidate17]
  rw [PointwiseScratch.dense_at rows "vmul_6" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_6" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values17

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written17 : RegionPair := ⟨"vmul_6","candidate_vmul_6",65536⟩

attribute [local irreducible] runOriginal17 runCandidate17 in
theorem pairedAt17 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_5 : 65536 ≤ limits "vmul_5") (cap_vmm : 65536 ≤ limits "vmm") (cap_candidate_vmul_5 : 65536 ≤ limits "candidate_vmul_5") (cap_candidate_vmm : 65536 ≤ limits "candidate_vmm") (cap_vmul_6 : 65536 ≤ limits "vmul_6") (cap_candidate_vmul_6 : 65536 ≤ limits "candidate_vmul_6") (same0 : ∀ off, off < 65536 → s.mem "vmul_5" off = t.mem "candidate_vmul_5" off) (same1 : ∀ off, off < 65536 → s.mem "vmm" off = t.mem "candidate_vmm" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal17 rows).surfaceBody (widthCandidate17 rows).surfaceBody
      ⟨"vmul_6","candidate_vmul_6",rows⟩ s t a b := by
  have leftSafe := safeOriginal17 rest rows s limits cap_vmul_5 cap_vmm fit (fit.trans cap_vmul_6)
  have rightSafe := safeCandidate17 rest rows t limits cap_candidate_vmul_5 cap_candidate_vmm fit (fit.trans cap_candidate_vmul_6)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal17 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate17 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_6" i=b.mem "candidate_vmul_6" i
    rw [ha,hb]
    exact values17 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal17 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate17 rest rows t r i outside

theorem pairedStage17 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_5 : 65536 ≤ limits "vmul_5") (cap_vmm : 65536 ≤ limits "vmm") (cap_candidate_vmul_5 : 65536 ≤ limits "candidate_vmul_5") (cap_candidate_vmm : 65536 ≤ limits "candidate_vmm") (cap_vmul_6 : 65536 ≤ limits "vmul_6") (cap_candidate_vmul_6 : 65536 ≤ limits "candidate_vmul_6") (same0 : ∀ off, off < 65536 → s.mem "vmul_5" off = t.mem "candidate_vmul_5" off) (same1 : ∀ off, off < 65536 → s.mem "vmm" off = t.mem "candidate_vmm" off) :
    ∃ a b, StageResult (model rest) limits original17.surfaceBody candidate17.surfaceBody written17 s t a b := by
  simpa only [widthOriginal17_exact,widthCandidate17_exact,written17] using
    pairedAt17 rest limits s t 65536 (Nat.le_refl _) cap_vmul_5 cap_vmm cap_candidate_vmul_5 cap_candidate_vmm cap_vmul_6 cap_candidate_vmul_6 same0 same1

#axiomsClean pairedAt17

#axiomsClean pairedStage17
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
