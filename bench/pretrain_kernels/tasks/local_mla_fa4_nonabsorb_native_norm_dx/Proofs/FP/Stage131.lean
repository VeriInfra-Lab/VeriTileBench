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

def widthOriginal131 (rows : Nat) : ComputeKernel :=
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vmul_31_ptr : RegionName := "vmul_31"
  let vmul_32_ptr : RegionName := "vmul_32"
  triton {
    r131_z = tl.arange($(rows))
    r131_value = (tl.load($(vmul_31_ptr) + ((((r131_z / $(32768)) % $(2)) * $(32768)) + (((r131_z / $(256)) % $(128)) * $(256)) + (r131_z % $(256))), dtype=tl.float32) * tl.load($(vto_copy_18_ptr) + ((((r131_z / $(32768)) % $(2)) * $(32768)) + (((r131_z / $(256)) % $(128)) * $(256)) + (r131_z % $(256))), dtype=tl.float32))
    r131_value = r131_value.to(tl.float32)
    r131_value = tl.broadcast_to(r131_value, [$(rows)])
    tl.store($(vmul_32_ptr) + r131_z, r131_value)
  }

theorem widthOriginal131_exact : widthOriginal131 65536=original131 := rfl

def runOriginal131 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal131 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal131,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal131 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_31") (lower1 : 65536≤b "vto_copy_18") (fit : rows≤65536) (out : rows≤b "vmul_32") :
    Safety.traceSafeList (model rest) b (widthOriginal131 rows).surfaceBody s := by
  simp [widthOriginal131,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal131 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_32" ∨ rows ≤ i) :
    (runOriginal131 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal131]
  exact DenseRoundtrip.dense_frame rows "vmul_32" _ _ r i outside

#axiomsClean safeOriginal131
#axiomsClean frameOriginal131

def widthCandidate131 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vmul_31_ptr : RegionName := "candidate_vmul_31"
  let candidate_vmul_32_ptr : RegionName := "candidate_vmul_32"
  triton {
    r131_z = tl.arange($(rows))
    r131_value = (tl.load($(candidate_vmul_31_ptr) + ((((r131_z / $(32768)) % $(2)) * $(32768)) + (((r131_z / $(256)) % $(128)) * $(256)) + (r131_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vto_copy_18_ptr) + ((((r131_z / $(32768)) % $(2)) * $(32768)) + (((r131_z / $(256)) % $(128)) * $(256)) + (r131_z % $(256))), dtype=tl.float32))
    r131_value = r131_value.to(tl.float32)
    r131_value = tl.broadcast_to(r131_value, [$(rows)])
    tl.store($(candidate_vmul_32_ptr) + r131_z, r131_value)
  }

theorem widthCandidate131_exact : widthCandidate131 65536=candidate131 := rfl

def runCandidate131 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate131 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate131,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate131 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_31") (lower1 : 65536≤b "candidate_vto_copy_18") (fit : rows≤65536) (out : rows≤b "candidate_vmul_32") :
    Safety.traceSafeList (model rest) b (widthCandidate131 rows).surfaceBody s := by
  simp [widthCandidate131,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate131 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_32" ∨ rows ≤ i) :
    (runCandidate131 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate131]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_32" _ _ r i outside

#axiomsClean safeCandidate131
#axiomsClean frameCandidate131

theorem values131 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_31" off=t.mem "candidate_vmul_31" off) (same1 : ∀ off, off<65536 → s.mem "vto_copy_18" off=t.mem "candidate_vto_copy_18" off)
    (j : Fin rows) :
    (runOriginal131 rest rows s).val.mem "vmul_32" j.val =
      (runCandidate131 rest rows t).val.mem "candidate_vmul_32" j.val := by
  have inside := j.isLt
  simp only [runOriginal131,runCandidate131]
  rw [PointwiseScratch.dense_at rows "vmul_32" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_32" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values131

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written131 : RegionPair := ⟨"vmul_32","candidate_vmul_32",65536⟩

attribute [local irreducible] runOriginal131 runCandidate131 in
theorem pairedAt131 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_31 : 65536 ≤ limits "vmul_31") (cap_vto_copy_18 : 65536 ≤ limits "vto_copy_18") (cap_candidate_vmul_31 : 65536 ≤ limits "candidate_vmul_31") (cap_candidate_vto_copy_18 : 65536 ≤ limits "candidate_vto_copy_18") (cap_vmul_32 : 65536 ≤ limits "vmul_32") (cap_candidate_vmul_32 : 65536 ≤ limits "candidate_vmul_32") (same0 : ∀ off, off < 65536 → s.mem "vmul_31" off = t.mem "candidate_vmul_31" off) (same1 : ∀ off, off < 65536 → s.mem "vto_copy_18" off = t.mem "candidate_vto_copy_18" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal131 rows).surfaceBody (widthCandidate131 rows).surfaceBody
      ⟨"vmul_32","candidate_vmul_32",rows⟩ s t a b := by
  have leftSafe := safeOriginal131 rest rows s limits cap_vmul_31 cap_vto_copy_18 fit (fit.trans cap_vmul_32)
  have rightSafe := safeCandidate131 rest rows t limits cap_candidate_vmul_31 cap_candidate_vto_copy_18 fit (fit.trans cap_candidate_vmul_32)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal131 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate131 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_32" i=b.mem "candidate_vmul_32" i
    rw [ha,hb]
    exact values131 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal131 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate131 rest rows t r i outside

theorem pairedStage131 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_31 : 65536 ≤ limits "vmul_31") (cap_vto_copy_18 : 65536 ≤ limits "vto_copy_18") (cap_candidate_vmul_31 : 65536 ≤ limits "candidate_vmul_31") (cap_candidate_vto_copy_18 : 65536 ≤ limits "candidate_vto_copy_18") (cap_vmul_32 : 65536 ≤ limits "vmul_32") (cap_candidate_vmul_32 : 65536 ≤ limits "candidate_vmul_32") (same0 : ∀ off, off < 65536 → s.mem "vmul_31" off = t.mem "candidate_vmul_31" off) (same1 : ∀ off, off < 65536 → s.mem "vto_copy_18" off = t.mem "candidate_vto_copy_18" off) :
    ∃ a b, StageResult (model rest) limits original131.surfaceBody candidate131.surfaceBody written131 s t a b := by
  simpa only [widthOriginal131_exact,widthCandidate131_exact,written131] using
    pairedAt131 rest limits s t 65536 (Nat.le_refl _) cap_vmul_31 cap_vto_copy_18 cap_candidate_vmul_31 cap_candidate_vto_copy_18 cap_vmul_32 cap_candidate_vmul_32 same0 same1

#axiomsClean pairedAt131

#axiomsClean pairedStage131
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
