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

def widthOriginal103 (rows : Nat) : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vto_copy_32_ptr : RegionName := "vto_copy_32"
  triton {
    r103_z = tl.arange($(rows))
    r103_value = tl.load($(vsum_1_ptr) + r103_z, dtype=tl.float32)
    r103_value = r103_value.to(tl.bfloat16)
    r103_value = tl.broadcast_to(r103_value, [$(rows)])
    tl.store($(vto_copy_32_ptr) + r103_z, r103_value)
  }

theorem widthOriginal103_exact : widthOriginal103 256=original103 := rfl

def runOriginal103 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal103 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal103,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal103 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vsum_1") (fit : rows≤256) (out : rows≤b "vto_copy_32") :
    Safety.traceSafeList (model rest) b (widthOriginal103 rows).surfaceBody s := by
  simp [widthOriginal103,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal103 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_32" ∨ rows ≤ i) :
    (runOriginal103 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal103]
  exact DenseRoundtrip.dense_frame rows "vto_copy_32" _ _ r i outside

#axiomsClean safeOriginal103
#axiomsClean frameOriginal103

def widthCandidate103 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  triton {
    r103_z = tl.arange($(rows))
    r103_value = tl.load($(candidate_vsum_1_ptr) + r103_z, dtype=tl.float32)
    r103_value = r103_value.to(tl.bfloat16)
    r103_value = tl.broadcast_to(r103_value, [$(rows)])
    tl.store($(candidate_vto_copy_32_ptr) + r103_z, r103_value)
  }

theorem widthCandidate103_exact : widthCandidate103 256=candidate103 := rfl

def runCandidate103 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate103 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate103,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate103 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "candidate_vsum_1") (fit : rows≤256) (out : rows≤b "candidate_vto_copy_32") :
    Safety.traceSafeList (model rest) b (widthCandidate103 rows).surfaceBody s := by
  simp [widthCandidate103,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate103 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_32" ∨ rows ≤ i) :
    (runCandidate103 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate103]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_32" _ _ r i outside

#axiomsClean safeCandidate103
#axiomsClean frameCandidate103

theorem values103 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<256 → s.mem "vsum_1" off=t.mem "candidate_vsum_1" off)
    (j : Fin rows) :
    (runOriginal103 rest rows s).val.mem "vto_copy_32" j.val =
      (runCandidate103 rest rows t).val.mem "candidate_vto_copy_32" j.val := by
  have inside := j.isLt
  simp only [runOriginal103,runCandidate103]
  rw [PointwiseScratch.dense_at rows "vto_copy_32" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_32" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values103

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written103 : RegionPair := ⟨"vto_copy_32","candidate_vto_copy_32",256⟩

attribute [local irreducible] runOriginal103 runCandidate103 in
theorem pairedAt103 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vsum_1 : 256 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 256 ≤ limits "candidate_vsum_1") (cap_vto_copy_32 : 256 ≤ limits "vto_copy_32") (cap_candidate_vto_copy_32 : 256 ≤ limits "candidate_vto_copy_32") (same0 : ∀ off, off < 256 → s.mem "vsum_1" off = t.mem "candidate_vsum_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal103 rows).surfaceBody (widthCandidate103 rows).surfaceBody
      ⟨"vto_copy_32","candidate_vto_copy_32",rows⟩ s t a b := by
  have leftSafe := safeOriginal103 rest rows s limits cap_vsum_1 fit (fit.trans cap_vto_copy_32)
  have rightSafe := safeCandidate103 rest rows t limits cap_candidate_vsum_1 fit (fit.trans cap_candidate_vto_copy_32)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal103 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate103 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_32" i=b.mem "candidate_vto_copy_32" i
    rw [ha,hb]
    exact values103 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal103 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate103 rest rows t r i outside

theorem pairedStage103 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_1 : 256 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 256 ≤ limits "candidate_vsum_1") (cap_vto_copy_32 : 256 ≤ limits "vto_copy_32") (cap_candidate_vto_copy_32 : 256 ≤ limits "candidate_vto_copy_32") (same0 : ∀ off, off < 256 → s.mem "vsum_1" off = t.mem "candidate_vsum_1" off) :
    ∃ a b, StageResult (model rest) limits original103.surfaceBody candidate103.surfaceBody written103 s t a b := by
  simpa only [widthOriginal103_exact,widthCandidate103_exact,written103] using
    pairedAt103 rest limits s t 256 (Nat.le_refl _) cap_vsum_1 cap_candidate_vsum_1 cap_vto_copy_32 cap_candidate_vto_copy_32 same0

#axiomsClean pairedAt103

#axiomsClean pairedStage103
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
