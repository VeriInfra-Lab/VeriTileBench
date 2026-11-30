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

def widthOriginal46 (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vmul_18_ptr : RegionName := "vmul_18"
  triton {
    r46_z = tl.arange($(rows))
    r46_value = (tl.load($(vmm_2_ptr) + ((((r46_z / $(4096)) % $(2)) * $(40960)) + (((r46_z / $(32)) % $(128)) * $(320)) + ((r46_z % $(32)) * $(2)) + $(256)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r46_value = r46_value.to(tl.bfloat16)
    r46_value = tl.broadcast_to(r46_value, [$(rows)])
    tl.store($(vmul_18_ptr) + r46_z, r46_value)
  }

theorem widthOriginal46_exact : widthOriginal46 8192=original46 := rfl

def runOriginal46 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal46 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal46,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal46 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 81920≤b "vmm_2") (fit : rows≤8192) (out : rows≤b "vmul_18") :
    Safety.traceSafeList (model rest) b (widthOriginal46 rows).surfaceBody s := by
  simp [widthOriginal46,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal46 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_18" ∨ rows ≤ i) :
    (runOriginal46 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal46]
  exact DenseRoundtrip.dense_frame rows "vmul_18" _ _ r i outside

#axiomsClean safeOriginal46
#axiomsClean frameOriginal46

def widthCandidate46 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmul_18_ptr : RegionName := "candidate_vmul_18"
  triton {
    r46_z = tl.arange($(rows))
    r46_value = (tl.load($(candidate_vmm_2_ptr) + ((((r46_z / $(4096)) % $(2)) * $(40960)) + (((r46_z / $(32)) % $(128)) * $(320)) + ((r46_z % $(32)) * $(2)) + $(256)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r46_value = r46_value.to(tl.bfloat16)
    r46_value = tl.broadcast_to(r46_value, [$(rows)])
    tl.store($(candidate_vmul_18_ptr) + r46_z, r46_value)
  }

theorem widthCandidate46_exact : widthCandidate46 8192=candidate46 := rfl

def runCandidate46 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate46 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate46,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate46 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 81920≤b "candidate_vmm_2") (fit : rows≤8192) (out : rows≤b "candidate_vmul_18") :
    Safety.traceSafeList (model rest) b (widthCandidate46 rows).surfaceBody s := by
  simp [widthCandidate46,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate46 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_18" ∨ rows ≤ i) :
    (runCandidate46 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate46]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_18" _ _ r i outside

#axiomsClean safeCandidate46
#axiomsClean frameCandidate46

theorem values46 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<81920 → s.mem "vmm_2" off=t.mem "candidate_vmm_2" off)
    (j : Fin rows) :
    (runOriginal46 rest rows s).val.mem "vmul_18" j.val =
      (runCandidate46 rest rows t).val.mem "candidate_vmul_18" j.val := by
  have inside := j.isLt
  simp only [runOriginal46,runCandidate46]
  rw [PointwiseScratch.dense_at rows "vmul_18" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_18" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values46

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written46 : RegionPair := ⟨"vmul_18","candidate_vmul_18",8192⟩

attribute [local irreducible] runOriginal46 runCandidate46 in
theorem pairedAt46 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vmul_18 : 8192 ≤ limits "vmul_18") (cap_candidate_vmul_18 : 8192 ≤ limits "candidate_vmul_18") (same0 : ∀ off, off < 81920 → s.mem "vmm_2" off = t.mem "candidate_vmm_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal46 rows).surfaceBody (widthCandidate46 rows).surfaceBody
      ⟨"vmul_18","candidate_vmul_18",rows⟩ s t a b := by
  have leftSafe := safeOriginal46 rest rows s limits cap_vmm_2 fit (fit.trans cap_vmul_18)
  have rightSafe := safeCandidate46 rest rows t limits cap_candidate_vmm_2 fit (fit.trans cap_candidate_vmul_18)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal46 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate46 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_18" i=b.mem "candidate_vmul_18" i
    rw [ha,hb]
    exact values46 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal46 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate46 rest rows t r i outside

theorem pairedStage46 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vmul_18 : 8192 ≤ limits "vmul_18") (cap_candidate_vmul_18 : 8192 ≤ limits "candidate_vmul_18") (same0 : ∀ off, off < 81920 → s.mem "vmm_2" off = t.mem "candidate_vmm_2" off) :
    ∃ a b, StageResult (model rest) limits original46.surfaceBody candidate46.surfaceBody written46 s t a b := by
  simpa only [widthOriginal46_exact,widthCandidate46_exact,written46] using
    pairedAt46 rest limits s t 8192 (Nat.le_refl _) cap_vmm_2 cap_candidate_vmm_2 cap_vmul_18 cap_candidate_vmul_18 same0

#axiomsClean pairedAt46

#axiomsClean pairedStage46
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
