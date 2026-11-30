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

def widthOriginal48 (rows : Nat) : ComputeKernel :=
  let vsub_1_ptr : RegionName := "vsub_1"
  let vadd_5_ptr : RegionName := "vadd_5"
  let vcat_1_ptr : RegionName := "vcat_1"
  triton {
    r48_z = tl.arange($(rows))
    r48_value = tl.where((r48_z % $(64)) < $(32), tl.load($(vsub_1_ptr) + ((((r48_z / $(8192)) % $(2)) * $(4096)) + (((r48_z / $(64)) % $(128)) * $(32)) + (((r48_z % $(64)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(vadd_5_ptr) + ((((r48_z / $(8192)) % $(2)) * $(4096)) + (((r48_z / $(64)) % $(128)) * $(32)) + (((r48_z % $(64)) - $(32)) % $(32))), dtype=tl.bfloat16))
    r48_value = r48_value.to(tl.bfloat16)
    r48_value = tl.broadcast_to(r48_value, [$(rows)])
    tl.store($(vcat_1_ptr) + r48_z, r48_value)
  }

theorem widthOriginal48_exact : widthOriginal48 16384=original48 := rfl

def runOriginal48 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal48 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal48 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vsub_1") (lower1 : 8192≤b "vadd_5") (fit : rows≤16384) (out : rows≤b "vcat_1") :
    Safety.traceSafeList (model rest) b (widthOriginal48 rows).surfaceBody s := by
  simp [widthOriginal48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal48 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_1" ∨ rows ≤ i) :
    (runOriginal48 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal48]
  exact DenseRoundtrip.dense_frame rows "vcat_1" _ _ r i outside

#axiomsClean safeOriginal48
#axiomsClean frameOriginal48

def widthCandidate48 (rows : Nat) : ComputeKernel :=
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  triton {
    r48_z = tl.arange($(rows))
    r48_value = tl.where((r48_z % $(64)) < $(32), tl.load($(candidate_vsub_1_ptr) + ((((r48_z / $(8192)) % $(2)) * $(4096)) + (((r48_z / $(64)) % $(128)) * $(32)) + (((r48_z % $(64)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(candidate_vadd_5_ptr) + ((((r48_z / $(8192)) % $(2)) * $(4096)) + (((r48_z / $(64)) % $(128)) * $(32)) + (((r48_z % $(64)) - $(32)) % $(32))), dtype=tl.bfloat16))
    r48_value = r48_value.to(tl.bfloat16)
    r48_value = tl.broadcast_to(r48_value, [$(rows)])
    tl.store($(candidate_vcat_1_ptr) + r48_z, r48_value)
  }

theorem widthCandidate48_exact : widthCandidate48 16384=candidate48 := rfl

def runCandidate48 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate48 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate48 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vsub_1") (lower1 : 8192≤b "candidate_vadd_5") (fit : rows≤16384) (out : rows≤b "candidate_vcat_1") :
    Safety.traceSafeList (model rest) b (widthCandidate48 rows).surfaceBody s := by
  simp [widthCandidate48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate48 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_1" ∨ rows ≤ i) :
    (runCandidate48 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate48]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_1" _ _ r i outside

#axiomsClean safeCandidate48
#axiomsClean frameCandidate48

theorem values48 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤16384)
    (same0 : ∀ off, off<8192 → s.mem "vsub_1" off=t.mem "candidate_vsub_1" off) (same1 : ∀ off, off<8192 → s.mem "vadd_5" off=t.mem "candidate_vadd_5" off)
    (j : Fin rows) :
    (runOriginal48 rest rows s).val.mem "vcat_1" j.val =
      (runCandidate48 rest rows t).val.mem "candidate_vcat_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal48,runCandidate48]
  rw [PointwiseScratch.dense_at rows "vcat_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vcat_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values48

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written48 : RegionPair := ⟨"vcat_1","candidate_vcat_1",16384⟩

attribute [local irreducible] runOriginal48 runCandidate48 in
theorem pairedAt48 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16384) (cap_vsub_1 : 8192 ≤ limits "vsub_1") (cap_vadd_5 : 8192 ≤ limits "vadd_5") (cap_candidate_vsub_1 : 8192 ≤ limits "candidate_vsub_1") (cap_candidate_vadd_5 : 8192 ≤ limits "candidate_vadd_5") (cap_vcat_1 : 16384 ≤ limits "vcat_1") (cap_candidate_vcat_1 : 16384 ≤ limits "candidate_vcat_1") (same0 : ∀ off, off < 8192 → s.mem "vsub_1" off = t.mem "candidate_vsub_1" off) (same1 : ∀ off, off < 8192 → s.mem "vadd_5" off = t.mem "candidate_vadd_5" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal48 rows).surfaceBody (widthCandidate48 rows).surfaceBody
      ⟨"vcat_1","candidate_vcat_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal48 rest rows s limits cap_vsub_1 cap_vadd_5 fit (fit.trans cap_vcat_1)
  have rightSafe := safeCandidate48 rest rows t limits cap_candidate_vsub_1 cap_candidate_vadd_5 fit (fit.trans cap_candidate_vcat_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal48 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate48 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vcat_1" i=b.mem "candidate_vcat_1" i
    rw [ha,hb]
    exact values48 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal48 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate48 rest rows t r i outside

theorem pairedStage48 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsub_1 : 8192 ≤ limits "vsub_1") (cap_vadd_5 : 8192 ≤ limits "vadd_5") (cap_candidate_vsub_1 : 8192 ≤ limits "candidate_vsub_1") (cap_candidate_vadd_5 : 8192 ≤ limits "candidate_vadd_5") (cap_vcat_1 : 16384 ≤ limits "vcat_1") (cap_candidate_vcat_1 : 16384 ≤ limits "candidate_vcat_1") (same0 : ∀ off, off < 8192 → s.mem "vsub_1" off = t.mem "candidate_vsub_1" off) (same1 : ∀ off, off < 8192 → s.mem "vadd_5" off = t.mem "candidate_vadd_5" off) :
    ∃ a b, StageResult (model rest) limits original48.surfaceBody candidate48.surfaceBody written48 s t a b := by
  simpa only [widthOriginal48_exact,widthCandidate48_exact,written48] using
    pairedAt48 rest limits s t 16384 (Nat.le_refl _) cap_vsub_1 cap_vadd_5 cap_candidate_vsub_1 cap_candidate_vadd_5 cap_vcat_1 cap_candidate_vcat_1 same0 same1

#axiomsClean pairedAt48

#axiomsClean pairedStage48
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
