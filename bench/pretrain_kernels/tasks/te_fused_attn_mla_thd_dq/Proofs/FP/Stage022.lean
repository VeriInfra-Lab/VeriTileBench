import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dq.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal22 (rows : Nat) : ComputeKernel :=
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = (tl.load($(vto_copy_3_ptr) + ((((r22_z / $(16384)) % $(4)) * $(16384)) + (((r22_z / $(128)) % $(128)) * $(128)) + (r22_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.07216878364870323, tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(vmul_1_ptr) + r22_z, r22_value)
  }

theorem widthOriginal22_exact : widthOriginal22 65536=original22 := rfl

def runOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal22 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vto_copy_3") (fit : rows≤65536) (out : rows≤b "vmul_1") :
    Safety.traceSafeList (model rest) b (widthOriginal22 rows).surfaceBody s := by
  simp [widthOriginal22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_1" ∨ rows ≤ i) :
    (runOriginal22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal22]
  exact DenseRoundtrip.dense_frame rows "vmul_1" _ _ r i outside

#axiomsClean safeOriginal22
#axiomsClean frameOriginal22

def widthCandidate22 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r22_z = tl.arange($(rows))
    r22_value = (tl.load($(candidate_vto_copy_3_ptr) + ((((r22_z / $(16384)) % $(4)) * $(16384)) + (((r22_z / $(128)) % $(128)) * $(128)) + (r22_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.07216878364870323, tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(candidate_vmul_1_ptr) + r22_z, r22_value)
  }

theorem widthCandidate22_exact : widthCandidate22 65536=candidate22 := rfl

def runCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate22 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vto_copy_3") (fit : rows≤65536) (out : rows≤b "candidate_vmul_1") :
    Safety.traceSafeList (model rest) b (widthCandidate22 rows).surfaceBody s := by
  simp [widthCandidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate22 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_1" ∨ rows ≤ i) :
    (runCandidate22 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate22]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_1" _ _ r i outside

#axiomsClean safeCandidate22
#axiomsClean frameCandidate22

theorem values22 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_3" off=t.mem "candidate_vto_copy_3" off)
    (j : Fin rows) :
    (runOriginal22 rest rows s).val.mem "vmul_1" j.val =
      (runCandidate22 rest rows t).val.mem "candidate_vmul_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal22,runCandidate22]
  rw [PointwiseScratch.dense_at rows "vmul_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values22

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written22 : RegionPair := ⟨"vmul_1","candidate_vmul_1",65536⟩

attribute [local irreducible] runOriginal22 runCandidate22 in
theorem pairedAt22 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_3 : 65536 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 65536 ≤ limits "candidate_vto_copy_3") (cap_vmul_1 : 65536 ≤ limits "vmul_1") (cap_candidate_vmul_1 : 65536 ≤ limits "candidate_vmul_1") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_3" off = t.mem "candidate_vto_copy_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal22 rows).surfaceBody (widthCandidate22 rows).surfaceBody
      ⟨"vmul_1","candidate_vmul_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal22 rest rows s limits cap_vto_copy_3 fit (fit.trans cap_vmul_1)
  have rightSafe := safeCandidate22 rest rows t limits cap_candidate_vto_copy_3 fit (fit.trans cap_candidate_vmul_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal22 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate22 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_1" i=b.mem "candidate_vmul_1" i
    rw [ha,hb]
    exact values22 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal22 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate22 rest rows t r i outside

theorem pairedStage22 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_3 : 65536 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 65536 ≤ limits "candidate_vto_copy_3") (cap_vmul_1 : 65536 ≤ limits "vmul_1") (cap_candidate_vmul_1 : 65536 ≤ limits "candidate_vmul_1") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_3" off = t.mem "candidate_vto_copy_3" off) :
    ∃ a b, StageResult (model rest) limits original22.surfaceBody candidate22.surfaceBody written22 s t a b := by
  simpa only [widthOriginal22_exact,widthCandidate22_exact,written22] using
    pairedAt22 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_3 cap_candidate_vto_copy_3 cap_vmul_1 cap_candidate_vmul_1 same0

#axiomsClean pairedAt22

#axiomsClean pairedStage22
end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
