import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal40 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vto_copy_3_ptr) + ((((z / $(67108864)) % $(2)) * $(67108864)) + (((z / $(16384)) % $(4096)) * $(16384)) + (((z / $(2048)) % $(8)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthOriginal40_exact : widthOriginal40 134217728=original40 := rfl

def runOriginal40 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal40 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal40,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal40 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "vto_copy_3") (fit : rows≤134217728) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthOriginal40 rows).surfaceBody s := by
  simp [widthOriginal40,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal40 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runOriginal40 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal40]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeOriginal40
#axiomsClean frameOriginal40

def widthCandidate40 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vto_copy_3_ptr) + ((((z / $(67108864)) % $(2)) * $(67108864)) + (((z / $(16384)) % $(4096)) * $(16384)) + (((z / $(2048)) % $(8)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate40_exact : widthCandidate40 134217728=candidate40 := rfl

def runCandidate40 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate40 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate40,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate40 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 134217728≤b "candidate_vto_copy_3") (fit : rows≤134217728) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate40 rows).surfaceBody s := by
  simp [widthCandidate40,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate40 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runCandidate40 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate40]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeCandidate40
#axiomsClean frameCandidate40

theorem values40 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤134217728)
    (same0 : ∀ off, off<134217728 → s.mem "vto_copy_3" off=t.mem "candidate_vto_copy_3" off)
    (j : Fin rows) :
    (runOriginal40 rest rows s).val.mem "out" j.val =
      (runCandidate40 rest rows t).val.mem "out" j.val := by
  have inside := j.isLt
  simp only [runOriginal40,runCandidate40]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ inside,
      PointwiseScratch.dense_at rows "out" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values40

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written40 : RegionPair := ⟨"out","out",134217728⟩

attribute [local irreducible] runOriginal40 runCandidate40 in
theorem pairedAt40 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_vto_copy_3 : 134217728 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 134217728 ≤ limits "candidate_vto_copy_3") (cap_out : 134217728 ≤ limits "out") (same0 : ∀ off, off < 134217728 → s.mem "vto_copy_3" off = t.mem "candidate_vto_copy_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal40 rows).surfaceBody (widthCandidate40 rows).surfaceBody
      ⟨"out","out",rows⟩ s t a b := by
  have leftSafe := safeOriginal40 rest rows s limits cap_vto_copy_3 fit (fit.trans cap_out)
  have rightSafe := safeCandidate40 rest rows t limits cap_candidate_vto_copy_3 fit (fit.trans cap_out)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal40 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate40 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "out" i=b.mem "out" i
    rw [ha,hb]
    exact values40 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal40 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate40 rest rows t r i outside

theorem pairedStage40 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_3 : 134217728 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 134217728 ≤ limits "candidate_vto_copy_3") (cap_out : 134217728 ≤ limits "out") (same0 : ∀ off, off < 134217728 → s.mem "vto_copy_3" off = t.mem "candidate_vto_copy_3" off) :
    ∃ a b, StageResult (model rest) limits original40.surfaceBody candidate40.surfaceBody written40 s t a b := by
  simpa only [widthOriginal40_exact,widthCandidate40_exact,written40] using
    pairedAt40 rest limits s t 134217728 (Nat.le_refl _) cap_vto_copy_3 cap_candidate_vto_copy_3 cap_out same0

#axiomsClean pairedAt40

#axiomsClean pairedStage40
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
