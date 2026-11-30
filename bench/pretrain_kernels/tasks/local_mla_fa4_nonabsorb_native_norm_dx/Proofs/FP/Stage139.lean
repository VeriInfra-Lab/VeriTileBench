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

def widthOriginal139 (rows : Nat) : ComputeKernel :=
  let vpow_4_ptr : RegionName := "vpow_4"
  let vmul_36_ptr : RegionName := "vmul_36"
  triton {
    r139_z = tl.arange($(rows))
    r139_value = (tl.load($(vpow_4_ptr) + ((((r139_z / $(32768)) % $(2)) * $(32768)) + (((r139_z / $(256)) % $(128)) * $(256)) + (r139_z % $(256))), dtype=tl.float32) * 2.0)
    r139_value = r139_value.to(tl.float32)
    r139_value = tl.broadcast_to(r139_value, [$(rows)])
    tl.store($(vmul_36_ptr) + r139_z, r139_value)
  }

theorem widthOriginal139_exact : widthOriginal139 65536=original139 := rfl

def runOriginal139 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal139 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal139,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal139 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vpow_4") (fit : rows≤65536) (out : rows≤b "vmul_36") :
    Safety.traceSafeList (model rest) b (widthOriginal139 rows).surfaceBody s := by
  simp [widthOriginal139,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal139 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_36" ∨ rows ≤ i) :
    (runOriginal139 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal139]
  exact DenseRoundtrip.dense_frame rows "vmul_36" _ _ r i outside

#axiomsClean safeOriginal139
#axiomsClean frameOriginal139

def widthCandidate139 (rows : Nat) : ComputeKernel :=
  let candidate_vpow_4_ptr : RegionName := "candidate_vpow_4"
  let candidate_vmul_36_ptr : RegionName := "candidate_vmul_36"
  triton {
    r139_z = tl.arange($(rows))
    r139_value = (tl.load($(candidate_vpow_4_ptr) + ((((r139_z / $(32768)) % $(2)) * $(32768)) + (((r139_z / $(256)) % $(128)) * $(256)) + (r139_z % $(256))), dtype=tl.float32) * 2.0)
    r139_value = r139_value.to(tl.float32)
    r139_value = tl.broadcast_to(r139_value, [$(rows)])
    tl.store($(candidate_vmul_36_ptr) + r139_z, r139_value)
  }

theorem widthCandidate139_exact : widthCandidate139 65536=candidate139 := rfl

def runCandidate139 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate139 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate139,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate139 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vpow_4") (fit : rows≤65536) (out : rows≤b "candidate_vmul_36") :
    Safety.traceSafeList (model rest) b (widthCandidate139 rows).surfaceBody s := by
  simp [widthCandidate139,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate139 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_36" ∨ rows ≤ i) :
    (runCandidate139 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate139]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_36" _ _ r i outside

#axiomsClean safeCandidate139
#axiomsClean frameCandidate139

theorem values139 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vpow_4" off=t.mem "candidate_vpow_4" off)
    (j : Fin rows) :
    (runOriginal139 rest rows s).val.mem "vmul_36" j.val =
      (runCandidate139 rest rows t).val.mem "candidate_vmul_36" j.val := by
  have inside := j.isLt
  simp only [runOriginal139,runCandidate139]
  rw [PointwiseScratch.dense_at rows "vmul_36" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_36" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values139

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written139 : RegionPair := ⟨"vmul_36","candidate_vmul_36",65536⟩

attribute [local irreducible] runOriginal139 runCandidate139 in
theorem pairedAt139 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vpow_4 : 65536 ≤ limits "vpow_4") (cap_candidate_vpow_4 : 65536 ≤ limits "candidate_vpow_4") (cap_vmul_36 : 65536 ≤ limits "vmul_36") (cap_candidate_vmul_36 : 65536 ≤ limits "candidate_vmul_36") (same0 : ∀ off, off < 65536 → s.mem "vpow_4" off = t.mem "candidate_vpow_4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal139 rows).surfaceBody (widthCandidate139 rows).surfaceBody
      ⟨"vmul_36","candidate_vmul_36",rows⟩ s t a b := by
  have leftSafe := safeOriginal139 rest rows s limits cap_vpow_4 fit (fit.trans cap_vmul_36)
  have rightSafe := safeCandidate139 rest rows t limits cap_candidate_vpow_4 fit (fit.trans cap_candidate_vmul_36)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal139 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate139 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_36" i=b.mem "candidate_vmul_36" i
    rw [ha,hb]
    exact values139 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal139 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate139 rest rows t r i outside

theorem pairedStage139 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vpow_4 : 65536 ≤ limits "vpow_4") (cap_candidate_vpow_4 : 65536 ≤ limits "candidate_vpow_4") (cap_vmul_36 : 65536 ≤ limits "vmul_36") (cap_candidate_vmul_36 : 65536 ≤ limits "candidate_vmul_36") (same0 : ∀ off, off < 65536 → s.mem "vpow_4" off = t.mem "candidate_vpow_4" off) :
    ∃ a b, StageResult (model rest) limits original139.surfaceBody candidate139.surfaceBody written139 s t a b := by
  simpa only [widthOriginal139_exact,widthCandidate139_exact,written139] using
    pairedAt139 rest limits s t 65536 (Nat.le_refl _) cap_vpow_4 cap_candidate_vpow_4 cap_vmul_36 cap_candidate_vmul_36 same0

#axiomsClean pairedAt139

#axiomsClean pairedStage139
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
