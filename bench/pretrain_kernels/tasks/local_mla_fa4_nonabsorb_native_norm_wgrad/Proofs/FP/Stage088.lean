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

def widthOriginal88 (rows : Nat) : ComputeKernel :=
  let vgt_ptr : RegionName := "vgt"
  let vsoftmax_backward_data_1_ptr : RegionName := "vsoftmax_backward_data_1"
  let vmasked_fill_5_ptr : RegionName := "vmasked_fill_5"
  triton {
    r88_z = tl.arange($(rows))
    r88_value = tl.where(tl.load($(vgt_ptr) + ((((r88_z / $(128)) % $(128)) * $(128)) + (r88_z % $(128))), dtype=tl.int1), 0.0, tl.load($(vsoftmax_backward_data_1_ptr) + ((((r88_z / $(16384)) % $(8)) * $(16384)) + (((r88_z / $(128)) % $(128)) * $(128)) + (r88_z % $(128))), dtype=tl.float32))
    r88_value = r88_value.to(tl.float32)
    r88_value = tl.broadcast_to(r88_value, [$(rows)])
    tl.store($(vmasked_fill_5_ptr) + r88_z, r88_value)
  }

theorem widthOriginal88_exact : widthOriginal88 131072=original88 := rfl

def runOriginal88 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal88 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal88 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vgt") (lower1 : 131072≤b "vsoftmax_backward_data_1") (fit : rows≤131072) (out : rows≤b "vmasked_fill_5") :
    Safety.traceSafeList (model rest) b (widthOriginal88 rows).surfaceBody s := by
  simp [widthOriginal88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal88 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmasked_fill_5" ∨ rows ≤ i) :
    (runOriginal88 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal88]
  exact DenseRoundtrip.dense_frame rows "vmasked_fill_5" _ _ r i outside

#axiomsClean safeOriginal88
#axiomsClean frameOriginal88

def widthCandidate88 (rows : Nat) : ComputeKernel :=
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  let candidate_vsoftmax_backward_data_1_ptr : RegionName := "candidate_vsoftmax_backward_data_1"
  let candidate_vmasked_fill_5_ptr : RegionName := "candidate_vmasked_fill_5"
  triton {
    r88_z = tl.arange($(rows))
    r88_value = tl.where(tl.load($(candidate_vgt_ptr) + ((((r88_z / $(128)) % $(128)) * $(128)) + (r88_z % $(128))), dtype=tl.int1), 0.0, tl.load($(candidate_vsoftmax_backward_data_1_ptr) + ((((r88_z / $(16384)) % $(8)) * $(16384)) + (((r88_z / $(128)) % $(128)) * $(128)) + (r88_z % $(128))), dtype=tl.float32))
    r88_value = r88_value.to(tl.float32)
    r88_value = tl.broadcast_to(r88_value, [$(rows)])
    tl.store($(candidate_vmasked_fill_5_ptr) + r88_z, r88_value)
  }

theorem widthCandidate88_exact : widthCandidate88 131072=candidate88 := rfl

def runCandidate88 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate88 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate88 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vgt") (lower1 : 131072≤b "candidate_vsoftmax_backward_data_1") (fit : rows≤131072) (out : rows≤b "candidate_vmasked_fill_5") :
    Safety.traceSafeList (model rest) b (widthCandidate88 rows).surfaceBody s := by
  simp [widthCandidate88,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate88 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmasked_fill_5" ∨ rows ≤ i) :
    (runCandidate88 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate88]
  exact DenseRoundtrip.dense_frame rows "candidate_vmasked_fill_5" _ _ r i outside

#axiomsClean safeCandidate88
#axiomsClean frameCandidate88

theorem values88 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<16384 → s.mem "vgt" off=t.mem "candidate_vgt" off) (same1 : ∀ off, off<131072 → s.mem "vsoftmax_backward_data_1" off=t.mem "candidate_vsoftmax_backward_data_1" off)
    (j : Fin rows) :
    (runOriginal88 rest rows s).val.mem "vmasked_fill_5" j.val =
      (runCandidate88 rest rows t).val.mem "candidate_vmasked_fill_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal88,runCandidate88]
  rw [PointwiseScratch.dense_at rows "vmasked_fill_5" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmasked_fill_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values88

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written88 : RegionPair := ⟨"vmasked_fill_5","candidate_vmasked_fill_5",131072⟩

attribute [local irreducible] runOriginal88 runCandidate88 in
theorem pairedAt88 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vgt : 16384 ≤ limits "vgt") (cap_vsoftmax_backward_data_1 : 131072 ≤ limits "vsoftmax_backward_data_1") (cap_candidate_vgt : 16384 ≤ limits "candidate_vgt") (cap_candidate_vsoftmax_backward_data_1 : 131072 ≤ limits "candidate_vsoftmax_backward_data_1") (cap_vmasked_fill_5 : 131072 ≤ limits "vmasked_fill_5") (cap_candidate_vmasked_fill_5 : 131072 ≤ limits "candidate_vmasked_fill_5") (same0 : ∀ off, off < 16384 → s.mem "vgt" off = t.mem "candidate_vgt" off) (same1 : ∀ off, off < 131072 → s.mem "vsoftmax_backward_data_1" off = t.mem "candidate_vsoftmax_backward_data_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal88 rows).surfaceBody (widthCandidate88 rows).surfaceBody
      ⟨"vmasked_fill_5","candidate_vmasked_fill_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal88 rest rows s limits cap_vgt cap_vsoftmax_backward_data_1 fit (fit.trans cap_vmasked_fill_5)
  have rightSafe := safeCandidate88 rest rows t limits cap_candidate_vgt cap_candidate_vsoftmax_backward_data_1 fit (fit.trans cap_candidate_vmasked_fill_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal88 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate88 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmasked_fill_5" i=b.mem "candidate_vmasked_fill_5" i
    rw [ha,hb]
    exact values88 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal88 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate88 rest rows t r i outside

theorem pairedStage88 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vgt : 16384 ≤ limits "vgt") (cap_vsoftmax_backward_data_1 : 131072 ≤ limits "vsoftmax_backward_data_1") (cap_candidate_vgt : 16384 ≤ limits "candidate_vgt") (cap_candidate_vsoftmax_backward_data_1 : 131072 ≤ limits "candidate_vsoftmax_backward_data_1") (cap_vmasked_fill_5 : 131072 ≤ limits "vmasked_fill_5") (cap_candidate_vmasked_fill_5 : 131072 ≤ limits "candidate_vmasked_fill_5") (same0 : ∀ off, off < 16384 → s.mem "vgt" off = t.mem "candidate_vgt" off) (same1 : ∀ off, off < 131072 → s.mem "vsoftmax_backward_data_1" off = t.mem "candidate_vsoftmax_backward_data_1" off) :
    ∃ a b, StageResult (model rest) limits original88.surfaceBody candidate88.surfaceBody written88 s t a b := by
  simpa only [widthOriginal88_exact,widthCandidate88_exact,written88] using
    pairedAt88 rest limits s t 131072 (Nat.le_refl _) cap_vgt cap_vsoftmax_backward_data_1 cap_candidate_vgt cap_candidate_vsoftmax_backward_data_1 cap_vmasked_fill_5 cap_candidate_vmasked_fill_5 same0 same1

#axiomsClean pairedAt88

#axiomsClean pairedStage88
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
