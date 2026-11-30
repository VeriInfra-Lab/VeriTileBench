import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dv.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal14 (rows : Nat) : ComputeKernel :=
  let vbmm_ptr : RegionName := "vbmm"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = (tl.load($(vbmm_ptr) + ((((r14_z / $(16384)) % $(4)) * $(16384)) + (((r14_z / $(128)) % $(128)) * $(128)) + (r14_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.07216878364870323, tl.bfloat16))
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(vmul_ptr) + r14_z, r14_value)
  }

theorem widthOriginal14_exact : widthOriginal14 65536=original14 := rfl

def runOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vbmm") (fit : rows≤65536) (out : rows≤b "vmul") :
    Safety.traceSafeList (model rest) b (widthOriginal14 rows).surfaceBody s := by
  simp [widthOriginal14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul" ∨ rows ≤ i) :
    (runOriginal14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal14]
  exact DenseRoundtrip.dense_frame rows "vmul" _ _ r i outside

#axiomsClean safeOriginal14
#axiomsClean frameOriginal14

def widthCandidate14 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r14_z = tl.arange($(rows))
    r14_value = (tl.load($(candidate_vbmm_ptr) + ((((r14_z / $(16384)) % $(4)) * $(16384)) + (((r14_z / $(128)) % $(128)) * $(128)) + (r14_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.07216878364870323, tl.bfloat16))
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(rows)])
    tl.store($(candidate_vmul_ptr) + r14_z, r14_value)
  }

theorem widthCandidate14_exact : widthCandidate14 65536=candidate14 := rfl

def runCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vbmm") (fit : rows≤65536) (out : rows≤b "candidate_vmul") :
    Safety.traceSafeList (model rest) b (widthCandidate14 rows).surfaceBody s := by
  simp [widthCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul" ∨ rows ≤ i) :
    (runCandidate14 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate14]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul" _ _ r i outside

#axiomsClean safeCandidate14
#axiomsClean frameCandidate14

theorem values14 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vbmm" off=t.mem "candidate_vbmm" off)
    (j : Fin rows) :
    (runOriginal14 rest rows s).val.mem "vmul" j.val =
      (runCandidate14 rest rows t).val.mem "candidate_vmul" j.val := by
  have inside := j.isLt
  simp only [runOriginal14,runCandidate14]
  rw [PointwiseScratch.dense_at rows "vmul" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values14

end
end VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written14 : RegionPair := ⟨"vmul","candidate_vmul",65536⟩

attribute [local irreducible] runOriginal14 runCandidate14 in
theorem pairedAt14 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vbmm : 65536 ≤ limits "vbmm") (cap_candidate_vbmm : 65536 ≤ limits "candidate_vbmm") (cap_vmul : 65536 ≤ limits "vmul") (cap_candidate_vmul : 65536 ≤ limits "candidate_vmul") (same0 : ∀ off, off < 65536 → s.mem "vbmm" off = t.mem "candidate_vbmm" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal14 rows).surfaceBody (widthCandidate14 rows).surfaceBody
      ⟨"vmul","candidate_vmul",rows⟩ s t a b := by
  have leftSafe := safeOriginal14 rest rows s limits cap_vbmm fit (fit.trans cap_vmul)
  have rightSafe := safeCandidate14 rest rows t limits cap_candidate_vbmm fit (fit.trans cap_candidate_vmul)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal14 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate14 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul" i=b.mem "candidate_vmul" i
    rw [ha,hb]
    exact values14 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal14 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate14 rest rows t r i outside

theorem pairedStage14 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm : 65536 ≤ limits "vbmm") (cap_candidate_vbmm : 65536 ≤ limits "candidate_vbmm") (cap_vmul : 65536 ≤ limits "vmul") (cap_candidate_vmul : 65536 ≤ limits "candidate_vmul") (same0 : ∀ off, off < 65536 → s.mem "vbmm" off = t.mem "candidate_vbmm" off) :
    ∃ a b, StageResult (model rest) limits original14.surfaceBody candidate14.surfaceBody written14 s t a b := by
  simpa only [widthOriginal14_exact,widthCandidate14_exact,written14] using
    pairedAt14 rest limits s t 65536 (Nat.le_refl _) cap_vbmm cap_candidate_vbmm cap_vmul cap_candidate_vmul same0

#axiomsClean pairedAt14

#axiomsClean pairedStage14
end
end VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
