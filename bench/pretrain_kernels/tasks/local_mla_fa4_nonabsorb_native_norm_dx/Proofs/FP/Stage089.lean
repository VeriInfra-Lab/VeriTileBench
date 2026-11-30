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

def widthOriginal89 (rows : Nat) : ComputeKernel :=
  let vbmm_11_ptr : RegionName := "vbmm_11"
  let vto_copy_29_ptr : RegionName := "vto_copy_29"
  triton {
    r89_z = tl.arange($(rows))
    r89_value = tl.load($(vbmm_11_ptr) + ((((r89_z / $(16384)) % $(8)) * $(16384)) + (((r89_z / $(128)) % $(128)) * $(128)) + (r89_z % $(128))), dtype=tl.bfloat16)
    r89_value = r89_value.to(tl.float32)
    r89_value = tl.broadcast_to(r89_value, [$(rows)])
    tl.store($(vto_copy_29_ptr) + r89_z, r89_value)
  }

theorem widthOriginal89_exact : widthOriginal89 131072=original89 := rfl

def runOriginal89 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal89 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal89,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal89 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vbmm_11") (fit : rows≤131072) (out : rows≤b "vto_copy_29") :
    Safety.traceSafeList (model rest) b (widthOriginal89 rows).surfaceBody s := by
  simp [widthOriginal89,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal89 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_29" ∨ rows ≤ i) :
    (runOriginal89 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal89]
  exact DenseRoundtrip.dense_frame rows "vto_copy_29" _ _ r i outside

#axiomsClean safeOriginal89
#axiomsClean frameOriginal89

def widthCandidate89 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_11_ptr : RegionName := "candidate_vbmm_11"
  let candidate_vto_copy_29_ptr : RegionName := "candidate_vto_copy_29"
  triton {
    r89_z = tl.arange($(rows))
    r89_value = tl.load($(candidate_vbmm_11_ptr) + ((((r89_z / $(16384)) % $(8)) * $(16384)) + (((r89_z / $(128)) % $(128)) * $(128)) + (r89_z % $(128))), dtype=tl.bfloat16)
    r89_value = r89_value.to(tl.float32)
    r89_value = tl.broadcast_to(r89_value, [$(rows)])
    tl.store($(candidate_vto_copy_29_ptr) + r89_z, r89_value)
  }

theorem widthCandidate89_exact : widthCandidate89 131072=candidate89 := rfl

def runCandidate89 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate89 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate89,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate89 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vbmm_11") (fit : rows≤131072) (out : rows≤b "candidate_vto_copy_29") :
    Safety.traceSafeList (model rest) b (widthCandidate89 rows).surfaceBody s := by
  simp [widthCandidate89,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate89 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_29" ∨ rows ≤ i) :
    (runCandidate89 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate89]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_29" _ _ r i outside

#axiomsClean safeCandidate89
#axiomsClean frameCandidate89

theorem values89 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vbmm_11" off=t.mem "candidate_vbmm_11" off)
    (j : Fin rows) :
    (runOriginal89 rest rows s).val.mem "vto_copy_29" j.val =
      (runCandidate89 rest rows t).val.mem "candidate_vto_copy_29" j.val := by
  have inside := j.isLt
  simp only [runOriginal89,runCandidate89]
  rw [PointwiseScratch.dense_at rows "vto_copy_29" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_29" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values89

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written89 : RegionPair := ⟨"vto_copy_29","candidate_vto_copy_29",131072⟩

attribute [local irreducible] runOriginal89 runCandidate89 in
theorem pairedAt89 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vbmm_11 : 131072 ≤ limits "vbmm_11") (cap_candidate_vbmm_11 : 131072 ≤ limits "candidate_vbmm_11") (cap_vto_copy_29 : 131072 ≤ limits "vto_copy_29") (cap_candidate_vto_copy_29 : 131072 ≤ limits "candidate_vto_copy_29") (same0 : ∀ off, off < 131072 → s.mem "vbmm_11" off = t.mem "candidate_vbmm_11" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal89 rows).surfaceBody (widthCandidate89 rows).surfaceBody
      ⟨"vto_copy_29","candidate_vto_copy_29",rows⟩ s t a b := by
  have leftSafe := safeOriginal89 rest rows s limits cap_vbmm_11 fit (fit.trans cap_vto_copy_29)
  have rightSafe := safeCandidate89 rest rows t limits cap_candidate_vbmm_11 fit (fit.trans cap_candidate_vto_copy_29)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal89 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate89 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_29" i=b.mem "candidate_vto_copy_29" i
    rw [ha,hb]
    exact values89 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal89 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate89 rest rows t r i outside

theorem pairedStage89 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_11 : 131072 ≤ limits "vbmm_11") (cap_candidate_vbmm_11 : 131072 ≤ limits "candidate_vbmm_11") (cap_vto_copy_29 : 131072 ≤ limits "vto_copy_29") (cap_candidate_vto_copy_29 : 131072 ≤ limits "candidate_vto_copy_29") (same0 : ∀ off, off < 131072 → s.mem "vbmm_11" off = t.mem "candidate_vbmm_11" off) :
    ∃ a b, StageResult (model rest) limits original89.surfaceBody candidate89.surfaceBody written89 s t a b := by
  simpa only [widthOriginal89_exact,widthCandidate89_exact,written89] using
    pairedAt89 rest limits s t 131072 (Nat.le_refl _) cap_vbmm_11 cap_candidate_vbmm_11 cap_vto_copy_29 cap_candidate_vto_copy_29 same0

#axiomsClean pairedAt89

#axiomsClean pairedStage89
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
