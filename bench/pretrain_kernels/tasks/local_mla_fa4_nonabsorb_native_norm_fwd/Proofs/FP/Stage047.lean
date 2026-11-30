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

def widthOriginal47 (rows : Nat) : ComputeKernel :=
  let vmul_17_ptr : RegionName := "vmul_17"
  let vmul_18_ptr : RegionName := "vmul_18"
  let vadd_5_ptr : RegionName := "vadd_5"
  triton {
    r47_z = tl.arange($(rows))
    r47_value = (tl.load($(vmul_17_ptr) + ((((r47_z / $(4096)) % $(2)) * $(4096)) + (((r47_z / $(32)) % $(128)) * $(32)) + (r47_z % $(32))), dtype=tl.bfloat16) + tl.load($(vmul_18_ptr) + ((((r47_z / $(4096)) % $(2)) * $(4096)) + (((r47_z / $(32)) % $(128)) * $(32)) + (r47_z % $(32))), dtype=tl.bfloat16))
    r47_value = r47_value.to(tl.bfloat16)
    r47_value = tl.broadcast_to(r47_value, [$(rows)])
    tl.store($(vadd_5_ptr) + r47_z, r47_value)
  }

theorem widthOriginal47_exact : widthOriginal47 8192=original47 := rfl

def runOriginal47 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal47 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal47,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal47 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vmul_17") (lower1 : 8192≤b "vmul_18") (fit : rows≤8192) (out : rows≤b "vadd_5") :
    Safety.traceSafeList (model rest) b (widthOriginal47 rows).surfaceBody s := by
  simp [widthOriginal47,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal47 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_5" ∨ rows ≤ i) :
    (runOriginal47 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal47]
  exact DenseRoundtrip.dense_frame rows "vadd_5" _ _ r i outside

#axiomsClean safeOriginal47
#axiomsClean frameOriginal47

def widthCandidate47 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_17_ptr : RegionName := "candidate_vmul_17"
  let candidate_vmul_18_ptr : RegionName := "candidate_vmul_18"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  triton {
    r47_z = tl.arange($(rows))
    r47_value = (tl.load($(candidate_vmul_17_ptr) + ((((r47_z / $(4096)) % $(2)) * $(4096)) + (((r47_z / $(32)) % $(128)) * $(32)) + (r47_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_18_ptr) + ((((r47_z / $(4096)) % $(2)) * $(4096)) + (((r47_z / $(32)) % $(128)) * $(32)) + (r47_z % $(32))), dtype=tl.bfloat16))
    r47_value = r47_value.to(tl.bfloat16)
    r47_value = tl.broadcast_to(r47_value, [$(rows)])
    tl.store($(candidate_vadd_5_ptr) + r47_z, r47_value)
  }

theorem widthCandidate47_exact : widthCandidate47 8192=candidate47 := rfl

def runCandidate47 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate47 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate47,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate47 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vmul_17") (lower1 : 8192≤b "candidate_vmul_18") (fit : rows≤8192) (out : rows≤b "candidate_vadd_5") :
    Safety.traceSafeList (model rest) b (widthCandidate47 rows).surfaceBody s := by
  simp [widthCandidate47,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate47 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_5" ∨ rows ≤ i) :
    (runCandidate47 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate47]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_5" _ _ r i outside

#axiomsClean safeCandidate47
#axiomsClean frameCandidate47

theorem values47 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<8192 → s.mem "vmul_17" off=t.mem "candidate_vmul_17" off) (same1 : ∀ off, off<8192 → s.mem "vmul_18" off=t.mem "candidate_vmul_18" off)
    (j : Fin rows) :
    (runOriginal47 rest rows s).val.mem "vadd_5" j.val =
      (runCandidate47 rest rows t).val.mem "candidate_vadd_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal47,runCandidate47]
  rw [PointwiseScratch.dense_at rows "vadd_5" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values47

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written47 : RegionPair := ⟨"vadd_5","candidate_vadd_5",8192⟩

attribute [local irreducible] runOriginal47 runCandidate47 in
theorem pairedAt47 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vmul_17 : 8192 ≤ limits "vmul_17") (cap_vmul_18 : 8192 ≤ limits "vmul_18") (cap_candidate_vmul_17 : 8192 ≤ limits "candidate_vmul_17") (cap_candidate_vmul_18 : 8192 ≤ limits "candidate_vmul_18") (cap_vadd_5 : 8192 ≤ limits "vadd_5") (cap_candidate_vadd_5 : 8192 ≤ limits "candidate_vadd_5") (same0 : ∀ off, off < 8192 → s.mem "vmul_17" off = t.mem "candidate_vmul_17" off) (same1 : ∀ off, off < 8192 → s.mem "vmul_18" off = t.mem "candidate_vmul_18" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal47 rows).surfaceBody (widthCandidate47 rows).surfaceBody
      ⟨"vadd_5","candidate_vadd_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal47 rest rows s limits cap_vmul_17 cap_vmul_18 fit (fit.trans cap_vadd_5)
  have rightSafe := safeCandidate47 rest rows t limits cap_candidate_vmul_17 cap_candidate_vmul_18 fit (fit.trans cap_candidate_vadd_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal47 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate47 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_5" i=b.mem "candidate_vadd_5" i
    rw [ha,hb]
    exact values47 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal47 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate47 rest rows t r i outside

theorem pairedStage47 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_17 : 8192 ≤ limits "vmul_17") (cap_vmul_18 : 8192 ≤ limits "vmul_18") (cap_candidate_vmul_17 : 8192 ≤ limits "candidate_vmul_17") (cap_candidate_vmul_18 : 8192 ≤ limits "candidate_vmul_18") (cap_vadd_5 : 8192 ≤ limits "vadd_5") (cap_candidate_vadd_5 : 8192 ≤ limits "candidate_vadd_5") (same0 : ∀ off, off < 8192 → s.mem "vmul_17" off = t.mem "candidate_vmul_17" off) (same1 : ∀ off, off < 8192 → s.mem "vmul_18" off = t.mem "candidate_vmul_18" off) :
    ∃ a b, StageResult (model rest) limits original47.surfaceBody candidate47.surfaceBody written47 s t a b := by
  simpa only [widthOriginal47_exact,widthCandidate47_exact,written47] using
    pairedAt47 rest limits s t 8192 (Nat.le_refl _) cap_vmul_17 cap_vmul_18 cap_candidate_vmul_17 cap_candidate_vmul_18 cap_vadd_5 cap_candidate_vadd_5 same0 same1

#axiomsClean pairedAt47

#axiomsClean pairedStage47
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
