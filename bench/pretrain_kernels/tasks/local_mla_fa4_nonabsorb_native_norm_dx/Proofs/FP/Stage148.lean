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

def widthOriginal148 (rows : Nat) : ComputeKernel :=
  let vto_copy_16_ptr : RegionName := "vto_copy_16"
  let vmul_38_ptr : RegionName := "vmul_38"
  let vmul_39_ptr : RegionName := "vmul_39"
  triton {
    r148_z = tl.arange($(rows))
    r148_value = (tl.load($(vmul_38_ptr) + ((((r148_z / $(32768)) % $(2)) * $(32768)) + (((r148_z / $(256)) % $(128)) * $(256)) + (r148_z % $(256))), dtype=tl.float32) * tl.load($(vto_copy_16_ptr) + ((((r148_z / $(32768)) % $(2)) * $(32768)) + (((r148_z / $(256)) % $(128)) * $(256)) + (r148_z % $(256))), dtype=tl.float32))
    r148_value = r148_value.to(tl.float32)
    r148_value = tl.broadcast_to(r148_value, [$(rows)])
    tl.store($(vmul_39_ptr) + r148_z, r148_value)
  }

theorem widthOriginal148_exact : widthOriginal148 65536=original148 := rfl

def runOriginal148 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal148 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal148,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal148 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_38") (lower1 : 65536≤b "vto_copy_16") (fit : rows≤65536) (out : rows≤b "vmul_39") :
    Safety.traceSafeList (model rest) b (widthOriginal148 rows).surfaceBody s := by
  simp [widthOriginal148,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal148 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_39" ∨ rows ≤ i) :
    (runOriginal148 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal148]
  exact DenseRoundtrip.dense_frame rows "vmul_39" _ _ r i outside

#axiomsClean safeOriginal148
#axiomsClean frameOriginal148

def widthCandidate148 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_16_ptr : RegionName := "candidate_vto_copy_16"
  let candidate_vmul_38_ptr : RegionName := "candidate_vmul_38"
  let candidate_vmul_39_ptr : RegionName := "candidate_vmul_39"
  triton {
    r148_z = tl.arange($(rows))
    r148_value = (tl.load($(candidate_vmul_38_ptr) + ((((r148_z / $(32768)) % $(2)) * $(32768)) + (((r148_z / $(256)) % $(128)) * $(256)) + (r148_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vto_copy_16_ptr) + ((((r148_z / $(32768)) % $(2)) * $(32768)) + (((r148_z / $(256)) % $(128)) * $(256)) + (r148_z % $(256))), dtype=tl.float32))
    r148_value = r148_value.to(tl.float32)
    r148_value = tl.broadcast_to(r148_value, [$(rows)])
    tl.store($(candidate_vmul_39_ptr) + r148_z, r148_value)
  }

theorem widthCandidate148_exact : widthCandidate148 65536=candidate148 := rfl

def runCandidate148 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate148 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate148,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate148 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_38") (lower1 : 65536≤b "candidate_vto_copy_16") (fit : rows≤65536) (out : rows≤b "candidate_vmul_39") :
    Safety.traceSafeList (model rest) b (widthCandidate148 rows).surfaceBody s := by
  simp [widthCandidate148,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate148 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_39" ∨ rows ≤ i) :
    (runCandidate148 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate148]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_39" _ _ r i outside

#axiomsClean safeCandidate148
#axiomsClean frameCandidate148

theorem values148 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_38" off=t.mem "candidate_vmul_38" off) (same1 : ∀ off, off<65536 → s.mem "vto_copy_16" off=t.mem "candidate_vto_copy_16" off)
    (j : Fin rows) :
    (runOriginal148 rest rows s).val.mem "vmul_39" j.val =
      (runCandidate148 rest rows t).val.mem "candidate_vmul_39" j.val := by
  have inside := j.isLt
  simp only [runOriginal148,runCandidate148]
  rw [PointwiseScratch.dense_at rows "vmul_39" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_39" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values148

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written148 : RegionPair := ⟨"vmul_39","candidate_vmul_39",65536⟩

attribute [local irreducible] runOriginal148 runCandidate148 in
theorem pairedAt148 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_38 : 65536 ≤ limits "vmul_38") (cap_vto_copy_16 : 65536 ≤ limits "vto_copy_16") (cap_candidate_vmul_38 : 65536 ≤ limits "candidate_vmul_38") (cap_candidate_vto_copy_16 : 65536 ≤ limits "candidate_vto_copy_16") (cap_vmul_39 : 65536 ≤ limits "vmul_39") (cap_candidate_vmul_39 : 65536 ≤ limits "candidate_vmul_39") (same0 : ∀ off, off < 65536 → s.mem "vmul_38" off = t.mem "candidate_vmul_38" off) (same1 : ∀ off, off < 65536 → s.mem "vto_copy_16" off = t.mem "candidate_vto_copy_16" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal148 rows).surfaceBody (widthCandidate148 rows).surfaceBody
      ⟨"vmul_39","candidate_vmul_39",rows⟩ s t a b := by
  have leftSafe := safeOriginal148 rest rows s limits cap_vmul_38 cap_vto_copy_16 fit (fit.trans cap_vmul_39)
  have rightSafe := safeCandidate148 rest rows t limits cap_candidate_vmul_38 cap_candidate_vto_copy_16 fit (fit.trans cap_candidate_vmul_39)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal148 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate148 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_39" i=b.mem "candidate_vmul_39" i
    rw [ha,hb]
    exact values148 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal148 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate148 rest rows t r i outside

theorem pairedStage148 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_38 : 65536 ≤ limits "vmul_38") (cap_vto_copy_16 : 65536 ≤ limits "vto_copy_16") (cap_candidate_vmul_38 : 65536 ≤ limits "candidate_vmul_38") (cap_candidate_vto_copy_16 : 65536 ≤ limits "candidate_vto_copy_16") (cap_vmul_39 : 65536 ≤ limits "vmul_39") (cap_candidate_vmul_39 : 65536 ≤ limits "candidate_vmul_39") (same0 : ∀ off, off < 65536 → s.mem "vmul_38" off = t.mem "candidate_vmul_38" off) (same1 : ∀ off, off < 65536 → s.mem "vto_copy_16" off = t.mem "candidate_vto_copy_16" off) :
    ∃ a b, StageResult (model rest) limits original148.surfaceBody candidate148.surfaceBody written148 s t a b := by
  simpa only [widthOriginal148_exact,widthCandidate148_exact,written148] using
    pairedAt148 rest limits s t 65536 (Nat.le_refl _) cap_vmul_38 cap_vto_copy_16 cap_candidate_vmul_38 cap_candidate_vto_copy_16 cap_vmul_39 cap_candidate_vmul_39 same0 same1

#axiomsClean pairedAt148

#axiomsClean pairedStage148
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
