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

def widthOriginal97 (rows : Nat) : ComputeKernel :=
  let vbmm_12_ptr : RegionName := "vbmm_12"
  let vto_copy_30_ptr : RegionName := "vto_copy_30"
  triton {
    r97_z = tl.arange($(rows))
    r97_value = tl.load($(vbmm_12_ptr) + ((((r97_z / $(24576)) % $(8)) * $(24576)) + ((r97_z % $(192)) * $(128)) + ((r97_z / $(192)) % $(128))), dtype=tl.float32)
    r97_value = r97_value.to(tl.bfloat16)
    r97_value = tl.broadcast_to(r97_value, [$(rows)])
    tl.store($(vto_copy_30_ptr) + r97_z, r97_value)
  }

theorem widthOriginal97_exact : widthOriginal97 196608=original97 := rfl

def runOriginal97 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal97 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal97,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal97 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "vbmm_12") (fit : rows≤196608) (out : rows≤b "vto_copy_30") :
    Safety.traceSafeList (model rest) b (widthOriginal97 rows).surfaceBody s := by
  simp [widthOriginal97,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal97 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_30" ∨ rows ≤ i) :
    (runOriginal97 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal97]
  exact DenseRoundtrip.dense_frame rows "vto_copy_30" _ _ r i outside

#axiomsClean safeOriginal97
#axiomsClean frameOriginal97

def widthCandidate97 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_12_ptr : RegionName := "candidate_vbmm_12"
  let candidate_vto_copy_30_ptr : RegionName := "candidate_vto_copy_30"
  triton {
    r97_z = tl.arange($(rows))
    r97_value = tl.load($(candidate_vbmm_12_ptr) + ((((r97_z / $(24576)) % $(8)) * $(24576)) + ((r97_z % $(192)) * $(128)) + ((r97_z / $(192)) % $(128))), dtype=tl.float32)
    r97_value = r97_value.to(tl.bfloat16)
    r97_value = tl.broadcast_to(r97_value, [$(rows)])
    tl.store($(candidate_vto_copy_30_ptr) + r97_z, r97_value)
  }

theorem widthCandidate97_exact : widthCandidate97 196608=candidate97 := rfl

def runCandidate97 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate97 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate97,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate97 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 196608≤b "candidate_vbmm_12") (fit : rows≤196608) (out : rows≤b "candidate_vto_copy_30") :
    Safety.traceSafeList (model rest) b (widthCandidate97 rows).surfaceBody s := by
  simp [widthCandidate97,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate97 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_30" ∨ rows ≤ i) :
    (runCandidate97 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate97]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_30" _ _ r i outside

#axiomsClean safeCandidate97
#axiomsClean frameCandidate97

theorem values97 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤196608)
    (same0 : ∀ off, off<196608 → s.mem "vbmm_12" off=t.mem "candidate_vbmm_12" off)
    (j : Fin rows) :
    (runOriginal97 rest rows s).val.mem "vto_copy_30" j.val =
      (runCandidate97 rest rows t).val.mem "candidate_vto_copy_30" j.val := by
  have inside := j.isLt
  simp only [runOriginal97,runCandidate97]
  rw [PointwiseScratch.dense_at rows "vto_copy_30" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_30" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values97

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written97 : RegionPair := ⟨"vto_copy_30","candidate_vto_copy_30",196608⟩

attribute [local irreducible] runOriginal97 runCandidate97 in
theorem pairedAt97 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 196608) (cap_vbmm_12 : 196608 ≤ limits "vbmm_12") (cap_candidate_vbmm_12 : 196608 ≤ limits "candidate_vbmm_12") (cap_vto_copy_30 : 196608 ≤ limits "vto_copy_30") (cap_candidate_vto_copy_30 : 196608 ≤ limits "candidate_vto_copy_30") (same0 : ∀ off, off < 196608 → s.mem "vbmm_12" off = t.mem "candidate_vbmm_12" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal97 rows).surfaceBody (widthCandidate97 rows).surfaceBody
      ⟨"vto_copy_30","candidate_vto_copy_30",rows⟩ s t a b := by
  have leftSafe := safeOriginal97 rest rows s limits cap_vbmm_12 fit (fit.trans cap_vto_copy_30)
  have rightSafe := safeCandidate97 rest rows t limits cap_candidate_vbmm_12 fit (fit.trans cap_candidate_vto_copy_30)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal97 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate97 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_30" i=b.mem "candidate_vto_copy_30" i
    rw [ha,hb]
    exact values97 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal97 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate97 rest rows t r i outside

theorem pairedStage97 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_12 : 196608 ≤ limits "vbmm_12") (cap_candidate_vbmm_12 : 196608 ≤ limits "candidate_vbmm_12") (cap_vto_copy_30 : 196608 ≤ limits "vto_copy_30") (cap_candidate_vto_copy_30 : 196608 ≤ limits "candidate_vto_copy_30") (same0 : ∀ off, off < 196608 → s.mem "vbmm_12" off = t.mem "candidate_vbmm_12" off) :
    ∃ a b, StageResult (model rest) limits original97.surfaceBody candidate97.surfaceBody written97 s t a b := by
  simpa only [widthOriginal97_exact,widthCandidate97_exact,written97] using
    pairedAt97 rest limits s t 196608 (Nat.le_refl _) cap_vbmm_12 cap_candidate_vbmm_12 cap_vto_copy_30 cap_candidate_vto_copy_30 same0

#axiomsClean pairedAt97

#axiomsClean pairedStage97
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
