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

def widthOriginal156 (rows : Nat) : ComputeKernel :=
  let vpow_6_ptr : RegionName := "vpow_6"
  let vmul_43_ptr : RegionName := "vmul_43"
  triton {
    r156_z = tl.arange($(rows))
    r156_value = (tl.load($(vpow_6_ptr) + ((((r156_z / $(32768)) % $(2)) * $(32768)) + (((r156_z / $(256)) % $(128)) * $(256)) + (r156_z % $(256))), dtype=tl.float32) * 2.0)
    r156_value = r156_value.to(tl.float32)
    r156_value = tl.broadcast_to(r156_value, [$(rows)])
    tl.store($(vmul_43_ptr) + r156_z, r156_value)
  }

theorem widthOriginal156_exact : widthOriginal156 65536=original156 := rfl

def runOriginal156 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal156 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal156,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal156 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vpow_6") (fit : rows≤65536) (out : rows≤b "vmul_43") :
    Safety.traceSafeList (model rest) b (widthOriginal156 rows).surfaceBody s := by
  simp [widthOriginal156,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal156 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_43" ∨ rows ≤ i) :
    (runOriginal156 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal156]
  exact DenseRoundtrip.dense_frame rows "vmul_43" _ _ r i outside

#axiomsClean safeOriginal156
#axiomsClean frameOriginal156

def widthCandidate156 (rows : Nat) : ComputeKernel :=
  let candidate_vpow_6_ptr : RegionName := "candidate_vpow_6"
  let candidate_vmul_43_ptr : RegionName := "candidate_vmul_43"
  triton {
    r156_z = tl.arange($(rows))
    r156_value = (tl.load($(candidate_vpow_6_ptr) + ((((r156_z / $(32768)) % $(2)) * $(32768)) + (((r156_z / $(256)) % $(128)) * $(256)) + (r156_z % $(256))), dtype=tl.float32) * 2.0)
    r156_value = r156_value.to(tl.float32)
    r156_value = tl.broadcast_to(r156_value, [$(rows)])
    tl.store($(candidate_vmul_43_ptr) + r156_z, r156_value)
  }

theorem widthCandidate156_exact : widthCandidate156 65536=candidate156 := rfl

def runCandidate156 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate156 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate156,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate156 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vpow_6") (fit : rows≤65536) (out : rows≤b "candidate_vmul_43") :
    Safety.traceSafeList (model rest) b (widthCandidate156 rows).surfaceBody s := by
  simp [widthCandidate156,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate156 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_43" ∨ rows ≤ i) :
    (runCandidate156 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate156]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_43" _ _ r i outside

#axiomsClean safeCandidate156
#axiomsClean frameCandidate156

theorem values156 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vpow_6" off=t.mem "candidate_vpow_6" off)
    (j : Fin rows) :
    (runOriginal156 rest rows s).val.mem "vmul_43" j.val =
      (runCandidate156 rest rows t).val.mem "candidate_vmul_43" j.val := by
  have inside := j.isLt
  simp only [runOriginal156,runCandidate156]
  rw [PointwiseScratch.dense_at rows "vmul_43" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_43" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values156

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written156 : RegionPair := ⟨"vmul_43","candidate_vmul_43",65536⟩

attribute [local irreducible] runOriginal156 runCandidate156 in
theorem pairedAt156 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vpow_6 : 65536 ≤ limits "vpow_6") (cap_candidate_vpow_6 : 65536 ≤ limits "candidate_vpow_6") (cap_vmul_43 : 65536 ≤ limits "vmul_43") (cap_candidate_vmul_43 : 65536 ≤ limits "candidate_vmul_43") (same0 : ∀ off, off < 65536 → s.mem "vpow_6" off = t.mem "candidate_vpow_6" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal156 rows).surfaceBody (widthCandidate156 rows).surfaceBody
      ⟨"vmul_43","candidate_vmul_43",rows⟩ s t a b := by
  have leftSafe := safeOriginal156 rest rows s limits cap_vpow_6 fit (fit.trans cap_vmul_43)
  have rightSafe := safeCandidate156 rest rows t limits cap_candidate_vpow_6 fit (fit.trans cap_candidate_vmul_43)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal156 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate156 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_43" i=b.mem "candidate_vmul_43" i
    rw [ha,hb]
    exact values156 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal156 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate156 rest rows t r i outside

theorem pairedStage156 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vpow_6 : 65536 ≤ limits "vpow_6") (cap_candidate_vpow_6 : 65536 ≤ limits "candidate_vpow_6") (cap_vmul_43 : 65536 ≤ limits "vmul_43") (cap_candidate_vmul_43 : 65536 ≤ limits "candidate_vmul_43") (same0 : ∀ off, off < 65536 → s.mem "vpow_6" off = t.mem "candidate_vpow_6" off) :
    ∃ a b, StageResult (model rest) limits original156.surfaceBody candidate156.surfaceBody written156 s t a b := by
  simpa only [widthOriginal156_exact,widthCandidate156_exact,written156] using
    pairedAt156 rest limits s t 65536 (Nat.le_refl _) cap_vpow_6 cap_candidate_vpow_6 cap_vmul_43 cap_candidate_vmul_43 same0

#axiomsClean pairedAt156

#axiomsClean pairedStage156
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
