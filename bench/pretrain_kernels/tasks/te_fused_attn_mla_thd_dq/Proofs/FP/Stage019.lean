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

def widthOriginal19 (rows : Nat) : ComputeKernel :=
  let vbmm_2_ptr : RegionName := "vbmm_2"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r19_z = tl.arange($(rows))
    r19_value = tl.load($(vbmm_2_ptr) + ((((r19_z / $(16384)) % $(4)) * $(16384)) + (((r19_z / $(128)) % $(128)) * $(128)) + (r19_z % $(128))), dtype=tl.bfloat16)
    r19_value = r19_value.to(tl.float32)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(vto_copy_2_ptr) + r19_z, r19_value)
  }

theorem widthOriginal19_exact : widthOriginal19 65536=original19 := rfl

def runOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal19 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vbmm_2") (fit : rows≤65536) (out : rows≤b "vto_copy_2") :
    Safety.traceSafeList (model rest) b (widthOriginal19 rows).surfaceBody s := by
  simp [widthOriginal19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal19 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_2" ∨ rows ≤ i) :
    (runOriginal19 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal19]
  exact DenseRoundtrip.dense_frame rows "vto_copy_2" _ _ r i outside

#axiomsClean safeOriginal19
#axiomsClean frameOriginal19

def widthCandidate19 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r19_z = tl.arange($(rows))
    r19_value = tl.load($(candidate_vbmm_2_ptr) + ((((r19_z / $(16384)) % $(4)) * $(16384)) + (((r19_z / $(128)) % $(128)) * $(128)) + (r19_z % $(128))), dtype=tl.bfloat16)
    r19_value = r19_value.to(tl.float32)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(candidate_vto_copy_2_ptr) + r19_z, r19_value)
  }

theorem widthCandidate19_exact : widthCandidate19 65536=candidate19 := rfl

def runCandidate19 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate19 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate19 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vbmm_2") (fit : rows≤65536) (out : rows≤b "candidate_vto_copy_2") :
    Safety.traceSafeList (model rest) b (widthCandidate19 rows).surfaceBody s := by
  simp [widthCandidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate19 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_2" ∨ rows ≤ i) :
    (runCandidate19 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate19]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_2" _ _ r i outside

#axiomsClean safeCandidate19
#axiomsClean frameCandidate19

theorem values19 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vbmm_2" off=t.mem "candidate_vbmm_2" off)
    (j : Fin rows) :
    (runOriginal19 rest rows s).val.mem "vto_copy_2" j.val =
      (runCandidate19 rest rows t).val.mem "candidate_vto_copy_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal19,runCandidate19]
  rw [PointwiseScratch.dense_at rows "vto_copy_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values19

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written19 : RegionPair := ⟨"vto_copy_2","candidate_vto_copy_2",65536⟩

attribute [local irreducible] runOriginal19 runCandidate19 in
theorem pairedAt19 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vbmm_2 : 65536 ≤ limits "vbmm_2") (cap_candidate_vbmm_2 : 65536 ≤ limits "candidate_vbmm_2") (cap_vto_copy_2 : 65536 ≤ limits "vto_copy_2") (cap_candidate_vto_copy_2 : 65536 ≤ limits "candidate_vto_copy_2") (same0 : ∀ off, off < 65536 → s.mem "vbmm_2" off = t.mem "candidate_vbmm_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal19 rows).surfaceBody (widthCandidate19 rows).surfaceBody
      ⟨"vto_copy_2","candidate_vto_copy_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal19 rest rows s limits cap_vbmm_2 fit (fit.trans cap_vto_copy_2)
  have rightSafe := safeCandidate19 rest rows t limits cap_candidate_vbmm_2 fit (fit.trans cap_candidate_vto_copy_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal19 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate19 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_2" i=b.mem "candidate_vto_copy_2" i
    rw [ha,hb]
    exact values19 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal19 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate19 rest rows t r i outside

theorem pairedStage19 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_2 : 65536 ≤ limits "vbmm_2") (cap_candidate_vbmm_2 : 65536 ≤ limits "candidate_vbmm_2") (cap_vto_copy_2 : 65536 ≤ limits "vto_copy_2") (cap_candidate_vto_copy_2 : 65536 ≤ limits "candidate_vto_copy_2") (same0 : ∀ off, off < 65536 → s.mem "vbmm_2" off = t.mem "candidate_vbmm_2" off) :
    ∃ a b, StageResult (model rest) limits original19.surfaceBody candidate19.surfaceBody written19 s t a b := by
  simpa only [widthOriginal19_exact,widthCandidate19_exact,written19] using
    pairedAt19 rest limits s t 65536 (Nat.le_refl _) cap_vbmm_2 cap_candidate_vbmm_2 cap_vto_copy_2 cap_candidate_vto_copy_2 same0

#axiomsClean pairedAt19

#axiomsClean pairedStage19
end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
