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

def widthOriginal141 (rows : Nat) : ComputeKernel :=
  let vmul_33_ptr : RegionName := "vmul_33"
  let vmul_37_ptr : RegionName := "vmul_37"
  let vadd_18_ptr : RegionName := "vadd_18"
  triton {
    r141_z = tl.arange($(rows))
    r141_value = (tl.load($(vmul_33_ptr) + ((((r141_z / $(32768)) % $(2)) * $(32768)) + (((r141_z / $(256)) % $(128)) * $(256)) + (r141_z % $(256))), dtype=tl.float32) + tl.load($(vmul_37_ptr) + ((((r141_z / $(32768)) % $(2)) * $(32768)) + (((r141_z / $(256)) % $(128)) * $(256)) + (r141_z % $(256))), dtype=tl.float32))
    r141_value = r141_value.to(tl.float32)
    r141_value = tl.broadcast_to(r141_value, [$(rows)])
    tl.store($(vadd_18_ptr) + r141_z, r141_value)
  }

theorem widthOriginal141_exact : widthOriginal141 65536=original141 := rfl

def runOriginal141 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal141 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal141,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal141 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_33") (lower1 : 65536≤b "vmul_37") (fit : rows≤65536) (out : rows≤b "vadd_18") :
    Safety.traceSafeList (model rest) b (widthOriginal141 rows).surfaceBody s := by
  simp [widthOriginal141,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal141 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_18" ∨ rows ≤ i) :
    (runOriginal141 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal141]
  exact DenseRoundtrip.dense_frame rows "vadd_18" _ _ r i outside

#axiomsClean safeOriginal141
#axiomsClean frameOriginal141

def widthCandidate141 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_33_ptr : RegionName := "candidate_vmul_33"
  let candidate_vmul_37_ptr : RegionName := "candidate_vmul_37"
  let candidate_vadd_18_ptr : RegionName := "candidate_vadd_18"
  triton {
    r141_z = tl.arange($(rows))
    r141_value = (tl.load($(candidate_vmul_33_ptr) + ((((r141_z / $(32768)) % $(2)) * $(32768)) + (((r141_z / $(256)) % $(128)) * $(256)) + (r141_z % $(256))), dtype=tl.float32) + tl.load($(candidate_vmul_37_ptr) + ((((r141_z / $(32768)) % $(2)) * $(32768)) + (((r141_z / $(256)) % $(128)) * $(256)) + (r141_z % $(256))), dtype=tl.float32))
    r141_value = r141_value.to(tl.float32)
    r141_value = tl.broadcast_to(r141_value, [$(rows)])
    tl.store($(candidate_vadd_18_ptr) + r141_z, r141_value)
  }

theorem widthCandidate141_exact : widthCandidate141 65536=candidate141 := rfl

def runCandidate141 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate141 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate141,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate141 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_33") (lower1 : 65536≤b "candidate_vmul_37") (fit : rows≤65536) (out : rows≤b "candidate_vadd_18") :
    Safety.traceSafeList (model rest) b (widthCandidate141 rows).surfaceBody s := by
  simp [widthCandidate141,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate141 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_18" ∨ rows ≤ i) :
    (runCandidate141 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate141]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_18" _ _ r i outside

#axiomsClean safeCandidate141
#axiomsClean frameCandidate141

theorem values141 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_33" off=t.mem "candidate_vmul_33" off) (same1 : ∀ off, off<65536 → s.mem "vmul_37" off=t.mem "candidate_vmul_37" off)
    (j : Fin rows) :
    (runOriginal141 rest rows s).val.mem "vadd_18" j.val =
      (runCandidate141 rest rows t).val.mem "candidate_vadd_18" j.val := by
  have inside := j.isLt
  simp only [runOriginal141,runCandidate141]
  rw [PointwiseScratch.dense_at rows "vadd_18" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_18" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values141

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written141 : RegionPair := ⟨"vadd_18","candidate_vadd_18",65536⟩

attribute [local irreducible] runOriginal141 runCandidate141 in
theorem pairedAt141 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_33 : 65536 ≤ limits "vmul_33") (cap_vmul_37 : 65536 ≤ limits "vmul_37") (cap_candidate_vmul_33 : 65536 ≤ limits "candidate_vmul_33") (cap_candidate_vmul_37 : 65536 ≤ limits "candidate_vmul_37") (cap_vadd_18 : 65536 ≤ limits "vadd_18") (cap_candidate_vadd_18 : 65536 ≤ limits "candidate_vadd_18") (same0 : ∀ off, off < 65536 → s.mem "vmul_33" off = t.mem "candidate_vmul_33" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_37" off = t.mem "candidate_vmul_37" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal141 rows).surfaceBody (widthCandidate141 rows).surfaceBody
      ⟨"vadd_18","candidate_vadd_18",rows⟩ s t a b := by
  have leftSafe := safeOriginal141 rest rows s limits cap_vmul_33 cap_vmul_37 fit (fit.trans cap_vadd_18)
  have rightSafe := safeCandidate141 rest rows t limits cap_candidate_vmul_33 cap_candidate_vmul_37 fit (fit.trans cap_candidate_vadd_18)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal141 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate141 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_18" i=b.mem "candidate_vadd_18" i
    rw [ha,hb]
    exact values141 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal141 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate141 rest rows t r i outside

theorem pairedStage141 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_33 : 65536 ≤ limits "vmul_33") (cap_vmul_37 : 65536 ≤ limits "vmul_37") (cap_candidate_vmul_33 : 65536 ≤ limits "candidate_vmul_33") (cap_candidate_vmul_37 : 65536 ≤ limits "candidate_vmul_37") (cap_vadd_18 : 65536 ≤ limits "vadd_18") (cap_candidate_vadd_18 : 65536 ≤ limits "candidate_vadd_18") (same0 : ∀ off, off < 65536 → s.mem "vmul_33" off = t.mem "candidate_vmul_33" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_37" off = t.mem "candidate_vmul_37" off) :
    ∃ a b, StageResult (model rest) limits original141.surfaceBody candidate141.surfaceBody written141 s t a b := by
  simpa only [widthOriginal141_exact,widthCandidate141_exact,written141] using
    pairedAt141 rest limits s t 65536 (Nat.le_refl _) cap_vmul_33 cap_vmul_37 cap_candidate_vmul_33 cap_candidate_vmul_37 cap_vadd_18 cap_candidate_vadd_18 same0 same1

#axiomsClean pairedAt141

#axiomsClean pairedStage141
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
