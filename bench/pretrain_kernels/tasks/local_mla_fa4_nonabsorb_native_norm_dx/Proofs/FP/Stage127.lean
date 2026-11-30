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

def widthOriginal127 (rows : Nat) : ComputeKernel :=
  let vslice_backward_8_ptr : RegionName := "vslice_backward_8"
  let vslice_backward_9_ptr : RegionName := "vslice_backward_9"
  let vadd_17_ptr : RegionName := "vadd_17"
  triton {
    r127_z = tl.arange($(rows))
    r127_value = (tl.load($(vslice_backward_8_ptr) + ((((r127_z / $(65536)) % $(2)) * $(65536)) + (((r127_z / $(8192)) % $(8)) * $(8192)) + (((r127_z / $(64)) % $(128)) * $(64)) + (r127_z % $(64))), dtype=tl.bfloat16) + tl.load($(vslice_backward_9_ptr) + ((((r127_z / $(65536)) % $(2)) * $(65536)) + (((r127_z / $(8192)) % $(8)) * $(8192)) + (((r127_z / $(64)) % $(128)) * $(64)) + (r127_z % $(64))), dtype=tl.bfloat16))
    r127_value = r127_value.to(tl.bfloat16)
    r127_value = tl.broadcast_to(r127_value, [$(rows)])
    tl.store($(vadd_17_ptr) + r127_z, r127_value)
  }

theorem widthOriginal127_exact : widthOriginal127 131072=original127 := rfl

def runOriginal127 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal127 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal127,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal127 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vslice_backward_8") (lower1 : 131072≤b "vslice_backward_9") (fit : rows≤131072) (out : rows≤b "vadd_17") :
    Safety.traceSafeList (model rest) b (widthOriginal127 rows).surfaceBody s := by
  simp [widthOriginal127,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal127 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_17" ∨ rows ≤ i) :
    (runOriginal127 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal127]
  exact DenseRoundtrip.dense_frame rows "vadd_17" _ _ r i outside

#axiomsClean safeOriginal127
#axiomsClean frameOriginal127

def widthCandidate127 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_8_ptr : RegionName := "candidate_vslice_backward_8"
  let candidate_vslice_backward_9_ptr : RegionName := "candidate_vslice_backward_9"
  let candidate_vadd_17_ptr : RegionName := "candidate_vadd_17"
  triton {
    r127_z = tl.arange($(rows))
    r127_value = (tl.load($(candidate_vslice_backward_8_ptr) + ((((r127_z / $(65536)) % $(2)) * $(65536)) + (((r127_z / $(8192)) % $(8)) * $(8192)) + (((r127_z / $(64)) % $(128)) * $(64)) + (r127_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_9_ptr) + ((((r127_z / $(65536)) % $(2)) * $(65536)) + (((r127_z / $(8192)) % $(8)) * $(8192)) + (((r127_z / $(64)) % $(128)) * $(64)) + (r127_z % $(64))), dtype=tl.bfloat16))
    r127_value = r127_value.to(tl.bfloat16)
    r127_value = tl.broadcast_to(r127_value, [$(rows)])
    tl.store($(candidate_vadd_17_ptr) + r127_z, r127_value)
  }

theorem widthCandidate127_exact : widthCandidate127 131072=candidate127 := rfl

def runCandidate127 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate127 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate127,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate127 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vslice_backward_8") (lower1 : 131072≤b "candidate_vslice_backward_9") (fit : rows≤131072) (out : rows≤b "candidate_vadd_17") :
    Safety.traceSafeList (model rest) b (widthCandidate127 rows).surfaceBody s := by
  simp [widthCandidate127,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate127 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_17" ∨ rows ≤ i) :
    (runCandidate127 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate127]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_17" _ _ r i outside

#axiomsClean safeCandidate127
#axiomsClean frameCandidate127

theorem values127 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vslice_backward_8" off=t.mem "candidate_vslice_backward_8" off) (same1 : ∀ off, off<131072 → s.mem "vslice_backward_9" off=t.mem "candidate_vslice_backward_9" off)
    (j : Fin rows) :
    (runOriginal127 rest rows s).val.mem "vadd_17" j.val =
      (runCandidate127 rest rows t).val.mem "candidate_vadd_17" j.val := by
  have inside := j.isLt
  simp only [runOriginal127,runCandidate127]
  rw [PointwiseScratch.dense_at rows "vadd_17" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_17" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values127

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written127 : RegionPair := ⟨"vadd_17","candidate_vadd_17",131072⟩

attribute [local irreducible] runOriginal127 runCandidate127 in
theorem pairedAt127 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vslice_backward_8 : 131072 ≤ limits "vslice_backward_8") (cap_vslice_backward_9 : 131072 ≤ limits "vslice_backward_9") (cap_candidate_vslice_backward_8 : 131072 ≤ limits "candidate_vslice_backward_8") (cap_candidate_vslice_backward_9 : 131072 ≤ limits "candidate_vslice_backward_9") (cap_vadd_17 : 131072 ≤ limits "vadd_17") (cap_candidate_vadd_17 : 131072 ≤ limits "candidate_vadd_17") (same0 : ∀ off, off < 131072 → s.mem "vslice_backward_8" off = t.mem "candidate_vslice_backward_8" off) (same1 : ∀ off, off < 131072 → s.mem "vslice_backward_9" off = t.mem "candidate_vslice_backward_9" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal127 rows).surfaceBody (widthCandidate127 rows).surfaceBody
      ⟨"vadd_17","candidate_vadd_17",rows⟩ s t a b := by
  have leftSafe := safeOriginal127 rest rows s limits cap_vslice_backward_8 cap_vslice_backward_9 fit (fit.trans cap_vadd_17)
  have rightSafe := safeCandidate127 rest rows t limits cap_candidate_vslice_backward_8 cap_candidate_vslice_backward_9 fit (fit.trans cap_candidate_vadd_17)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal127 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate127 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_17" i=b.mem "candidate_vadd_17" i
    rw [ha,hb]
    exact values127 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal127 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate127 rest rows t r i outside

theorem pairedStage127 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vslice_backward_8 : 131072 ≤ limits "vslice_backward_8") (cap_vslice_backward_9 : 131072 ≤ limits "vslice_backward_9") (cap_candidate_vslice_backward_8 : 131072 ≤ limits "candidate_vslice_backward_8") (cap_candidate_vslice_backward_9 : 131072 ≤ limits "candidate_vslice_backward_9") (cap_vadd_17 : 131072 ≤ limits "vadd_17") (cap_candidate_vadd_17 : 131072 ≤ limits "candidate_vadd_17") (same0 : ∀ off, off < 131072 → s.mem "vslice_backward_8" off = t.mem "candidate_vslice_backward_8" off) (same1 : ∀ off, off < 131072 → s.mem "vslice_backward_9" off = t.mem "candidate_vslice_backward_9" off) :
    ∃ a b, StageResult (model rest) limits original127.surfaceBody candidate127.surfaceBody written127 s t a b := by
  simpa only [widthOriginal127_exact,widthCandidate127_exact,written127] using
    pairedAt127 rest limits s t 131072 (Nat.le_refl _) cap_vslice_backward_8 cap_vslice_backward_9 cap_candidate_vslice_backward_8 cap_candidate_vslice_backward_9 cap_vadd_17 cap_candidate_vadd_17 same0 same1

#axiomsClean pairedAt127

#axiomsClean pairedStage127
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
