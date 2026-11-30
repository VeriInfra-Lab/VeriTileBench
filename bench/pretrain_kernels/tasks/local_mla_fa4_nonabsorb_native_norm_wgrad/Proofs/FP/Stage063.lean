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

def widthOriginal63 (rows : Nat) : ComputeKernel :=
  let vcat_2_ptr : RegionName := "vcat_2"
  let vto_copy_24_ptr : RegionName := "vto_copy_24"
  triton {
    r63_z = tl.arange($(rows))
    r63_value = tl.load($(vcat_2_ptr) + ((((r63_z / $(192)) % $(128)) * $(1536)) + (((r63_z / $(24576)) % $(8)) * $(192)) + (r63_z % $(192)) + $(196608)), dtype=tl.bfloat16)
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(rows)])
    tl.store($(vto_copy_24_ptr) + r63_z, r63_value)
  }

theorem widthOriginal63_exact : widthOriginal63 196608=original63 := rfl

def runOriginal63 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal63 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal63 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vcat_2") (fit : rows≤196608) (out : rows≤b "vto_copy_24") :
    Safety.traceSafeList (model rest) b (widthOriginal63 rows).surfaceBody s := by
  simp [widthOriginal63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal63 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_24" ∨ rows ≤ i) :
    (runOriginal63 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal63]
  exact DenseRoundtrip.dense_frame rows "vto_copy_24" _ _ r i outside

#axiomsClean safeOriginal63
#axiomsClean frameOriginal63

def widthCandidate63 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  triton {
    r63_z = tl.arange($(rows))
    r63_value = tl.load($(candidate_vcat_2_ptr) + ((((r63_z / $(192)) % $(128)) * $(1536)) + (((r63_z / $(24576)) % $(8)) * $(192)) + (r63_z % $(192)) + $(196608)), dtype=tl.bfloat16)
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(rows)])
    tl.store($(candidate_vto_copy_24_ptr) + r63_z, r63_value)
  }

theorem widthCandidate63_exact : widthCandidate63 196608=candidate63 := rfl

def runCandidate63 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate63 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate63 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vcat_2") (fit : rows≤196608) (out : rows≤b "candidate_vto_copy_24") :
    Safety.traceSafeList (model rest) b (widthCandidate63 rows).surfaceBody s := by
  simp [widthCandidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate63 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_24" ∨ rows ≤ i) :
    (runCandidate63 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate63]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_24" _ _ r i outside

#axiomsClean safeCandidate63
#axiomsClean frameCandidate63

theorem values63 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤196608)
    (same0 : ∀ off, off<393216 → s.mem "vcat_2" off=t.mem "candidate_vcat_2" off)
    (j : Fin rows) :
    (runOriginal63 rest rows s).val.mem "vto_copy_24" j.val =
      (runCandidate63 rest rows t).val.mem "candidate_vto_copy_24" j.val := by
  have inside := j.isLt
  simp only [runOriginal63,runCandidate63]
  rw [PointwiseScratch.dense_at rows "vto_copy_24" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_24" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values63

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written63 : RegionPair := ⟨"vto_copy_24","candidate_vto_copy_24",196608⟩

attribute [local irreducible] runOriginal63 runCandidate63 in
theorem pairedAt63 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 196608) (cap_vcat_2 : 393216 ≤ limits "vcat_2") (cap_candidate_vcat_2 : 393216 ≤ limits "candidate_vcat_2") (cap_vto_copy_24 : 196608 ≤ limits "vto_copy_24") (cap_candidate_vto_copy_24 : 196608 ≤ limits "candidate_vto_copy_24") (same0 : ∀ off, off < 393216 → s.mem "vcat_2" off = t.mem "candidate_vcat_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal63 rows).surfaceBody (widthCandidate63 rows).surfaceBody
      ⟨"vto_copy_24","candidate_vto_copy_24",rows⟩ s t a b := by
  have leftSafe := safeOriginal63 rest rows s limits cap_vcat_2 fit (fit.trans cap_vto_copy_24)
  have rightSafe := safeCandidate63 rest rows t limits cap_candidate_vcat_2 fit (fit.trans cap_candidate_vto_copy_24)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal63 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate63 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_24" i=b.mem "candidate_vto_copy_24" i
    rw [ha,hb]
    exact values63 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal63 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate63 rest rows t r i outside

theorem pairedStage63 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vcat_2 : 393216 ≤ limits "vcat_2") (cap_candidate_vcat_2 : 393216 ≤ limits "candidate_vcat_2") (cap_vto_copy_24 : 196608 ≤ limits "vto_copy_24") (cap_candidate_vto_copy_24 : 196608 ≤ limits "candidate_vto_copy_24") (same0 : ∀ off, off < 393216 → s.mem "vcat_2" off = t.mem "candidate_vcat_2" off) :
    ∃ a b, StageResult (model rest) limits original63.surfaceBody candidate63.surfaceBody written63 s t a b := by
  simpa only [widthOriginal63_exact,widthCandidate63_exact,written63] using
    pairedAt63 rest limits s t 196608 (Nat.le_refl _) cap_vcat_2 cap_candidate_vcat_2 cap_vto_copy_24 cap_candidate_vto_copy_24 same0

#axiomsClean pairedAt63

#axiomsClean pairedStage63
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
