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

def widthOriginal104 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vto_copy_32_ptr : RegionName := "vto_copy_32"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vto_copy_32_ptr) + z, dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthOriginal104_exact : widthOriginal104 256=original104 := rfl

def runOriginal104 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal104 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal104 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vto_copy_32") (fit : rows≤256) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthOriginal104 rows).surfaceBody s := by
  simp [widthOriginal104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal104 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runOriginal104 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal104]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeOriginal104
#axiomsClean frameOriginal104

def widthCandidate104 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vto_copy_32_ptr) + z, dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate104_exact : widthCandidate104 256=candidate104 := rfl

def runCandidate104 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate104 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate104 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "candidate_vto_copy_32") (fit : rows≤256) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate104 rows).surfaceBody s := by
  simp [widthCandidate104,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate104 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runCandidate104 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate104]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeCandidate104
#axiomsClean frameCandidate104

theorem values104 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<256 → s.mem "vto_copy_32" off=t.mem "candidate_vto_copy_32" off)
    (j : Fin rows) :
    (runOriginal104 rest rows s).val.mem "out" j.val =
      (runCandidate104 rest rows t).val.mem "out" j.val := by
  have inside := j.isLt
  simp only [runOriginal104,runCandidate104]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ inside,
      PointwiseScratch.dense_at rows "out" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values104

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written104 : RegionPair := ⟨"out","out",256⟩

attribute [local irreducible] runOriginal104 runCandidate104 in
theorem pairedAt104 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vto_copy_32 : 256 ≤ limits "vto_copy_32") (cap_candidate_vto_copy_32 : 256 ≤ limits "candidate_vto_copy_32") (cap_out : 256 ≤ limits "out") (same0 : ∀ off, off < 256 → s.mem "vto_copy_32" off = t.mem "candidate_vto_copy_32" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal104 rows).surfaceBody (widthCandidate104 rows).surfaceBody
      ⟨"out","out",rows⟩ s t a b := by
  have leftSafe := safeOriginal104 rest rows s limits cap_vto_copy_32 fit (fit.trans cap_out)
  have rightSafe := safeCandidate104 rest rows t limits cap_candidate_vto_copy_32 fit (fit.trans cap_out)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal104 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate104 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "out" i=b.mem "out" i
    rw [ha,hb]
    exact values104 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal104 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate104 rest rows t r i outside

theorem pairedStage104 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_32 : 256 ≤ limits "vto_copy_32") (cap_candidate_vto_copy_32 : 256 ≤ limits "candidate_vto_copy_32") (cap_out : 256 ≤ limits "out") (same0 : ∀ off, off < 256 → s.mem "vto_copy_32" off = t.mem "candidate_vto_copy_32" off) :
    ∃ a b, StageResult (model rest) limits original104.surfaceBody candidate104.surfaceBody written104 s t a b := by
  simpa only [widthOriginal104_exact,widthCandidate104_exact,written104] using
    pairedAt104 rest limits s t 256 (Nat.le_refl _) cap_vto_copy_32 cap_candidate_vto_copy_32 cap_out same0

#axiomsClean pairedAt104

#axiomsClean pairedStage104
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
