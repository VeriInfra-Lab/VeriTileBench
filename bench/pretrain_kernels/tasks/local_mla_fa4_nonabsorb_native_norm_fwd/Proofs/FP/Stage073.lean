import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal73 (rows : Nat) : ComputeKernel :=
  let vsoftmax_1_ptr : RegionName := "vsoftmax_1"
  let vto_copy_25_ptr : RegionName := "vto_copy_25"
  triton {
    r73_z = tl.arange($(rows))
    r73_value = tl.load($(vsoftmax_1_ptr) + ((((r73_z / $(16384)) % $(8)) * $(16384)) + (((r73_z / $(128)) % $(128)) * $(128)) + (r73_z % $(128))), dtype=tl.float32)
    r73_value = r73_value.to(tl.bfloat16)
    r73_value = tl.broadcast_to(r73_value, [$(rows)])
    tl.store($(vto_copy_25_ptr) + r73_z, r73_value)
  }

theorem widthOriginal73_exact : widthOriginal73 131072=original73 := rfl

def runOriginal73 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal73 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal73 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vsoftmax_1") (fit : rows≤131072) (out : rows≤b "vto_copy_25") :
    Safety.traceSafeList (model rest) b (widthOriginal73 rows).surfaceBody s := by
  simp [widthOriginal73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal73 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_25" ∨ rows ≤ i) :
    (runOriginal73 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal73]
  exact DenseRoundtrip.dense_frame rows "vto_copy_25" _ _ r i outside

#axiomsClean safeOriginal73
#axiomsClean frameOriginal73

def widthCandidate73 (rows : Nat) : ComputeKernel :=
  let candidate_vsoftmax_1_ptr : RegionName := "candidate_vsoftmax_1"
  let candidate_vto_copy_25_ptr : RegionName := "candidate_vto_copy_25"
  triton {
    r73_z = tl.arange($(rows))
    r73_value = tl.load($(candidate_vsoftmax_1_ptr) + ((((r73_z / $(16384)) % $(8)) * $(16384)) + (((r73_z / $(128)) % $(128)) * $(128)) + (r73_z % $(128))), dtype=tl.float32)
    r73_value = r73_value.to(tl.bfloat16)
    r73_value = tl.broadcast_to(r73_value, [$(rows)])
    tl.store($(candidate_vto_copy_25_ptr) + r73_z, r73_value)
  }

theorem widthCandidate73_exact : widthCandidate73 131072=candidate73 := rfl

def runCandidate73 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate73 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate73 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vsoftmax_1") (fit : rows≤131072) (out : rows≤b "candidate_vto_copy_25") :
    Safety.traceSafeList (model rest) b (widthCandidate73 rows).surfaceBody s := by
  simp [widthCandidate73,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate73 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_25" ∨ rows ≤ i) :
    (runCandidate73 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate73]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_25" _ _ r i outside

#axiomsClean safeCandidate73
#axiomsClean frameCandidate73

theorem values73 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vsoftmax_1" off=t.mem "candidate_vsoftmax_1" off)
    (j : Fin rows) :
    (runOriginal73 rest rows s).val.mem "vto_copy_25" j.val =
      (runCandidate73 rest rows t).val.mem "candidate_vto_copy_25" j.val := by
  have inside := j.isLt
  simp only [runOriginal73,runCandidate73]
  rw [PointwiseScratch.dense_at rows "vto_copy_25" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_25" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values73

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written73 : RegionPair := ⟨"vto_copy_25","candidate_vto_copy_25",131072⟩

attribute [local irreducible] runOriginal73 runCandidate73 in
theorem pairedAt73 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vsoftmax_1 : 131072 ≤ limits "vsoftmax_1") (cap_candidate_vsoftmax_1 : 131072 ≤ limits "candidate_vsoftmax_1") (cap_vto_copy_25 : 131072 ≤ limits "vto_copy_25") (cap_candidate_vto_copy_25 : 131072 ≤ limits "candidate_vto_copy_25") (same0 : ∀ off, off < 131072 → s.mem "vsoftmax_1" off = t.mem "candidate_vsoftmax_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal73 rows).surfaceBody (widthCandidate73 rows).surfaceBody
      ⟨"vto_copy_25","candidate_vto_copy_25",rows⟩ s t a b := by
  have leftSafe := safeOriginal73 rest rows s limits cap_vsoftmax_1 fit (fit.trans cap_vto_copy_25)
  have rightSafe := safeCandidate73 rest rows t limits cap_candidate_vsoftmax_1 fit (fit.trans cap_candidate_vto_copy_25)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal73 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate73 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_25" i=b.mem "candidate_vto_copy_25" i
    rw [ha,hb]
    exact values73 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal73 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate73 rest rows t r i outside

theorem pairedStage73 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsoftmax_1 : 131072 ≤ limits "vsoftmax_1") (cap_candidate_vsoftmax_1 : 131072 ≤ limits "candidate_vsoftmax_1") (cap_vto_copy_25 : 131072 ≤ limits "vto_copy_25") (cap_candidate_vto_copy_25 : 131072 ≤ limits "candidate_vto_copy_25") (same0 : ∀ off, off < 131072 → s.mem "vsoftmax_1" off = t.mem "candidate_vsoftmax_1" off) :
    ∃ a b, StageResult (model rest) limits original73.surfaceBody candidate73.surfaceBody written73 s t a b := by
  simpa only [widthOriginal73_exact,widthCandidate73_exact,written73] using
    pairedAt73 rest limits s t 131072 (Nat.le_refl _) cap_vsoftmax_1 cap_candidate_vsoftmax_1 cap_vto_copy_25 cap_candidate_vto_copy_25 same0

#axiomsClean pairedAt73

#axiomsClean pairedStage73
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
