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

def widthOriginal78 (rows : Nat) : ComputeKernel :=
  let vgt_1_ptr : RegionName := "vgt_1"
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  let vmasked_fill_4_ptr : RegionName := "vmasked_fill_4"
  triton {
    r78_z = tl.arange($(rows))
    r78_value = tl.where(tl.load($(vgt_1_ptr) + ((((r78_z / $(128)) % $(128)) * $(128)) + (r78_z % $(128))), dtype=tl.int1), 0.0, tl.load($(vsoftmax_backward_data_ptr) + ((((r78_z / $(16384)) % $(8)) * $(16384)) + (((r78_z / $(128)) % $(128)) * $(128)) + (r78_z % $(128))), dtype=tl.float32))
    r78_value = r78_value.to(tl.float32)
    r78_value = tl.broadcast_to(r78_value, [$(rows)])
    tl.store($(vmasked_fill_4_ptr) + r78_z, r78_value)
  }

theorem widthOriginal78_exact : widthOriginal78 131072=original78 := rfl

def runOriginal78 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal78 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal78,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal78 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vgt_1") (lower1 : 131072≤b "vsoftmax_backward_data") (fit : rows≤131072) (out : rows≤b "vmasked_fill_4") :
    Safety.traceSafeList (model rest) b (widthOriginal78 rows).surfaceBody s := by
  simp [widthOriginal78,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal78 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmasked_fill_4" ∨ rows ≤ i) :
    (runOriginal78 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal78]
  exact DenseRoundtrip.dense_frame rows "vmasked_fill_4" _ _ r i outside

#axiomsClean safeOriginal78
#axiomsClean frameOriginal78

def widthCandidate78 (rows : Nat) : ComputeKernel :=
  let candidate_vgt_1_ptr : RegionName := "candidate_vgt_1"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  let candidate_vmasked_fill_4_ptr : RegionName := "candidate_vmasked_fill_4"
  triton {
    r78_z = tl.arange($(rows))
    r78_value = tl.where(tl.load($(candidate_vgt_1_ptr) + ((((r78_z / $(128)) % $(128)) * $(128)) + (r78_z % $(128))), dtype=tl.int1), 0.0, tl.load($(candidate_vsoftmax_backward_data_ptr) + ((((r78_z / $(16384)) % $(8)) * $(16384)) + (((r78_z / $(128)) % $(128)) * $(128)) + (r78_z % $(128))), dtype=tl.float32))
    r78_value = r78_value.to(tl.float32)
    r78_value = tl.broadcast_to(r78_value, [$(rows)])
    tl.store($(candidate_vmasked_fill_4_ptr) + r78_z, r78_value)
  }

theorem widthCandidate78_exact : widthCandidate78 131072=candidate78 := rfl

def runCandidate78 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate78 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate78,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate78 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vgt_1") (lower1 : 131072≤b "candidate_vsoftmax_backward_data") (fit : rows≤131072) (out : rows≤b "candidate_vmasked_fill_4") :
    Safety.traceSafeList (model rest) b (widthCandidate78 rows).surfaceBody s := by
  simp [widthCandidate78,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate78 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmasked_fill_4" ∨ rows ≤ i) :
    (runCandidate78 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate78]
  exact DenseRoundtrip.dense_frame rows "candidate_vmasked_fill_4" _ _ r i outside

#axiomsClean safeCandidate78
#axiomsClean frameCandidate78

theorem values78 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<16384 → s.mem "vgt_1" off=t.mem "candidate_vgt_1" off) (same1 : ∀ off, off<131072 → s.mem "vsoftmax_backward_data" off=t.mem "candidate_vsoftmax_backward_data" off)
    (j : Fin rows) :
    (runOriginal78 rest rows s).val.mem "vmasked_fill_4" j.val =
      (runCandidate78 rest rows t).val.mem "candidate_vmasked_fill_4" j.val := by
  have inside := j.isLt
  simp only [runOriginal78,runCandidate78]
  rw [PointwiseScratch.dense_at rows "vmasked_fill_4" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmasked_fill_4" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values78

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written78 : RegionPair := ⟨"vmasked_fill_4","candidate_vmasked_fill_4",131072⟩

attribute [local irreducible] runOriginal78 runCandidate78 in
theorem pairedAt78 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vgt_1 : 16384 ≤ limits "vgt_1") (cap_vsoftmax_backward_data : 131072 ≤ limits "vsoftmax_backward_data") (cap_candidate_vgt_1 : 16384 ≤ limits "candidate_vgt_1") (cap_candidate_vsoftmax_backward_data : 131072 ≤ limits "candidate_vsoftmax_backward_data") (cap_vmasked_fill_4 : 131072 ≤ limits "vmasked_fill_4") (cap_candidate_vmasked_fill_4 : 131072 ≤ limits "candidate_vmasked_fill_4") (same0 : ∀ off, off < 16384 → s.mem "vgt_1" off = t.mem "candidate_vgt_1" off) (same1 : ∀ off, off < 131072 → s.mem "vsoftmax_backward_data" off = t.mem "candidate_vsoftmax_backward_data" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal78 rows).surfaceBody (widthCandidate78 rows).surfaceBody
      ⟨"vmasked_fill_4","candidate_vmasked_fill_4",rows⟩ s t a b := by
  have leftSafe := safeOriginal78 rest rows s limits cap_vgt_1 cap_vsoftmax_backward_data fit (fit.trans cap_vmasked_fill_4)
  have rightSafe := safeCandidate78 rest rows t limits cap_candidate_vgt_1 cap_candidate_vsoftmax_backward_data fit (fit.trans cap_candidate_vmasked_fill_4)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal78 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate78 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmasked_fill_4" i=b.mem "candidate_vmasked_fill_4" i
    rw [ha,hb]
    exact values78 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal78 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate78 rest rows t r i outside

theorem pairedStage78 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vgt_1 : 16384 ≤ limits "vgt_1") (cap_vsoftmax_backward_data : 131072 ≤ limits "vsoftmax_backward_data") (cap_candidate_vgt_1 : 16384 ≤ limits "candidate_vgt_1") (cap_candidate_vsoftmax_backward_data : 131072 ≤ limits "candidate_vsoftmax_backward_data") (cap_vmasked_fill_4 : 131072 ≤ limits "vmasked_fill_4") (cap_candidate_vmasked_fill_4 : 131072 ≤ limits "candidate_vmasked_fill_4") (same0 : ∀ off, off < 16384 → s.mem "vgt_1" off = t.mem "candidate_vgt_1" off) (same1 : ∀ off, off < 131072 → s.mem "vsoftmax_backward_data" off = t.mem "candidate_vsoftmax_backward_data" off) :
    ∃ a b, StageResult (model rest) limits original78.surfaceBody candidate78.surfaceBody written78 s t a b := by
  simpa only [widthOriginal78_exact,widthCandidate78_exact,written78] using
    pairedAt78 rest limits s t 131072 (Nat.le_refl _) cap_vgt_1 cap_vsoftmax_backward_data cap_candidate_vgt_1 cap_candidate_vsoftmax_backward_data cap_vmasked_fill_4 cap_candidate_vmasked_fill_4 same0 same1

#axiomsClean pairedAt78

#axiomsClean pairedStage78
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
