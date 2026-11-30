import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal76 (rows : Nat) : ComputeKernel :=
  let vbmm_7_ptr : RegionName := "vbmm_7"
  let vto_copy_27_ptr : RegionName := "vto_copy_27"
  triton {
    r76_z = tl.arange($(rows))
    r76_value = tl.load($(vbmm_7_ptr) + ((((r76_z / $(16384)) % $(8)) * $(16384)) + (((r76_z / $(128)) % $(128)) * $(128)) + (r76_z % $(128))), dtype=tl.bfloat16)
    r76_value = r76_value.to(tl.float32)
    r76_value = tl.broadcast_to(r76_value, [$(rows)])
    tl.store($(vto_copy_27_ptr) + r76_z, r76_value)
  }

theorem widthOriginal76_exact : widthOriginal76 131072=original76 := rfl

def runOriginal76 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal76 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal76 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vbmm_7") (fit : rows≤131072) (out : rows≤b "vto_copy_27") :
    Safety.traceSafeList (model rest) b (widthOriginal76 rows).surfaceBody s := by
  simp [widthOriginal76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal76 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_27" ∨ rows ≤ i) :
    (runOriginal76 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal76]
  exact DenseRoundtrip.dense_frame rows "vto_copy_27" _ _ r i outside

#axiomsClean safeOriginal76
#axiomsClean frameOriginal76

def widthCandidate76 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_7_ptr : RegionName := "candidate_vbmm_7"
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  triton {
    r76_z = tl.arange($(rows))
    r76_value = tl.load($(candidate_vbmm_7_ptr) + ((((r76_z / $(16384)) % $(8)) * $(16384)) + (((r76_z / $(128)) % $(128)) * $(128)) + (r76_z % $(128))), dtype=tl.bfloat16)
    r76_value = r76_value.to(tl.float32)
    r76_value = tl.broadcast_to(r76_value, [$(rows)])
    tl.store($(candidate_vto_copy_27_ptr) + r76_z, r76_value)
  }

theorem widthCandidate76_exact : widthCandidate76 131072=candidate76 := rfl

def runCandidate76 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate76 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate76 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vbmm_7") (fit : rows≤131072) (out : rows≤b "candidate_vto_copy_27") :
    Safety.traceSafeList (model rest) b (widthCandidate76 rows).surfaceBody s := by
  simp [widthCandidate76,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate76 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_27" ∨ rows ≤ i) :
    (runCandidate76 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate76]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_27" _ _ r i outside

#axiomsClean safeCandidate76
#axiomsClean frameCandidate76

theorem values76 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vbmm_7" off=t.mem "candidate_vbmm_7" off)
    (j : Fin rows) :
    (runOriginal76 rest rows s).val.mem "vto_copy_27" j.val =
      (runCandidate76 rest rows t).val.mem "candidate_vto_copy_27" j.val := by
  have inside := j.isLt
  simp only [runOriginal76,runCandidate76]
  rw [PointwiseScratch.dense_at rows "vto_copy_27" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_27" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values76

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written76 : RegionPair := ⟨"vto_copy_27","candidate_vto_copy_27",131072⟩

attribute [local irreducible] runOriginal76 runCandidate76 in
theorem pairedAt76 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vbmm_7 : 131072 ≤ limits "vbmm_7") (cap_candidate_vbmm_7 : 131072 ≤ limits "candidate_vbmm_7") (cap_vto_copy_27 : 131072 ≤ limits "vto_copy_27") (cap_candidate_vto_copy_27 : 131072 ≤ limits "candidate_vto_copy_27") (same0 : ∀ off, off < 131072 → s.mem "vbmm_7" off = t.mem "candidate_vbmm_7" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal76 rows).surfaceBody (widthCandidate76 rows).surfaceBody
      ⟨"vto_copy_27","candidate_vto_copy_27",rows⟩ s t a b := by
  have leftSafe := safeOriginal76 rest rows s limits cap_vbmm_7 fit (fit.trans cap_vto_copy_27)
  have rightSafe := safeCandidate76 rest rows t limits cap_candidate_vbmm_7 fit (fit.trans cap_candidate_vto_copy_27)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal76 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate76 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_27" i=b.mem "candidate_vto_copy_27" i
    rw [ha,hb]
    exact values76 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal76 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate76 rest rows t r i outside

theorem pairedStage76 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_7 : 131072 ≤ limits "vbmm_7") (cap_candidate_vbmm_7 : 131072 ≤ limits "candidate_vbmm_7") (cap_vto_copy_27 : 131072 ≤ limits "vto_copy_27") (cap_candidate_vto_copy_27 : 131072 ≤ limits "candidate_vto_copy_27") (same0 : ∀ off, off < 131072 → s.mem "vbmm_7" off = t.mem "candidate_vbmm_7" off) :
    ∃ a b, StageResult (model rest) limits original76.surfaceBody candidate76.surfaceBody written76 s t a b := by
  simpa only [widthOriginal76_exact,widthCandidate76_exact,written76] using
    pairedAt76 rest limits s t 131072 (Nat.le_refl _) cap_vbmm_7 cap_candidate_vbmm_7 cap_vto_copy_27 cap_candidate_vto_copy_27 same0

#axiomsClean pairedAt76

#axiomsClean pairedStage76
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
