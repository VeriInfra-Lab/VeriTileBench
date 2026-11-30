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

def widthOriginal91 (rows : Nat) : ComputeKernel :=
  let vgt_ptr : RegionName := "vgt"
  let vsoftmax_backward_data_1_ptr : RegionName := "vsoftmax_backward_data_1"
  let vmasked_fill_5_ptr : RegionName := "vmasked_fill_5"
  triton {
    r91_z = tl.arange($(rows))
    r91_value = tl.where(tl.load($(vgt_ptr) + ((((r91_z / $(128)) % $(128)) * $(128)) + (r91_z % $(128))), dtype=tl.int1), 0.0, tl.load($(vsoftmax_backward_data_1_ptr) + ((((r91_z / $(16384)) % $(8)) * $(16384)) + (((r91_z / $(128)) % $(128)) * $(128)) + (r91_z % $(128))), dtype=tl.float32))
    r91_value = r91_value.to(tl.float32)
    r91_value = tl.broadcast_to(r91_value, [$(rows)])
    tl.store($(vmasked_fill_5_ptr) + r91_z, r91_value)
  }

theorem widthOriginal91_exact : widthOriginal91 131072=original91 := rfl

def runOriginal91 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal91 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal91 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vgt") (lower1 : 131072≤b "vsoftmax_backward_data_1") (fit : rows≤131072) (out : rows≤b "vmasked_fill_5") :
    Safety.traceSafeList (model rest) b (widthOriginal91 rows).surfaceBody s := by
  simp [widthOriginal91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal91 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmasked_fill_5" ∨ rows ≤ i) :
    (runOriginal91 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal91]
  exact DenseRoundtrip.dense_frame rows "vmasked_fill_5" _ _ r i outside

#axiomsClean safeOriginal91
#axiomsClean frameOriginal91

def widthCandidate91 (rows : Nat) : ComputeKernel :=
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  let candidate_vsoftmax_backward_data_1_ptr : RegionName := "candidate_vsoftmax_backward_data_1"
  let candidate_vmasked_fill_5_ptr : RegionName := "candidate_vmasked_fill_5"
  triton {
    r91_z = tl.arange($(rows))
    r91_value = tl.where(tl.load($(candidate_vgt_ptr) + ((((r91_z / $(128)) % $(128)) * $(128)) + (r91_z % $(128))), dtype=tl.int1), 0.0, tl.load($(candidate_vsoftmax_backward_data_1_ptr) + ((((r91_z / $(16384)) % $(8)) * $(16384)) + (((r91_z / $(128)) % $(128)) * $(128)) + (r91_z % $(128))), dtype=tl.float32))
    r91_value = r91_value.to(tl.float32)
    r91_value = tl.broadcast_to(r91_value, [$(rows)])
    tl.store($(candidate_vmasked_fill_5_ptr) + r91_z, r91_value)
  }

theorem widthCandidate91_exact : widthCandidate91 131072=candidate91 := rfl

def runCandidate91 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate91 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate91 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vgt") (lower1 : 131072≤b "candidate_vsoftmax_backward_data_1") (fit : rows≤131072) (out : rows≤b "candidate_vmasked_fill_5") :
    Safety.traceSafeList (model rest) b (widthCandidate91 rows).surfaceBody s := by
  simp [widthCandidate91,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate91 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmasked_fill_5" ∨ rows ≤ i) :
    (runCandidate91 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate91]
  exact DenseRoundtrip.dense_frame rows "candidate_vmasked_fill_5" _ _ r i outside

#axiomsClean safeCandidate91
#axiomsClean frameCandidate91

theorem values91 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<16384 → s.mem "vgt" off=t.mem "candidate_vgt" off) (same1 : ∀ off, off<131072 → s.mem "vsoftmax_backward_data_1" off=t.mem "candidate_vsoftmax_backward_data_1" off)
    (j : Fin rows) :
    (runOriginal91 rest rows s).val.mem "vmasked_fill_5" j.val =
      (runCandidate91 rest rows t).val.mem "candidate_vmasked_fill_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal91,runCandidate91]
  rw [PointwiseScratch.dense_at rows "vmasked_fill_5" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmasked_fill_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values91

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written91 : RegionPair := ⟨"vmasked_fill_5","candidate_vmasked_fill_5",131072⟩

attribute [local irreducible] runOriginal91 runCandidate91 in
theorem pairedAt91 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vgt : 16384 ≤ limits "vgt") (cap_vsoftmax_backward_data_1 : 131072 ≤ limits "vsoftmax_backward_data_1") (cap_candidate_vgt : 16384 ≤ limits "candidate_vgt") (cap_candidate_vsoftmax_backward_data_1 : 131072 ≤ limits "candidate_vsoftmax_backward_data_1") (cap_vmasked_fill_5 : 131072 ≤ limits "vmasked_fill_5") (cap_candidate_vmasked_fill_5 : 131072 ≤ limits "candidate_vmasked_fill_5") (same0 : ∀ off, off < 16384 → s.mem "vgt" off = t.mem "candidate_vgt" off) (same1 : ∀ off, off < 131072 → s.mem "vsoftmax_backward_data_1" off = t.mem "candidate_vsoftmax_backward_data_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal91 rows).surfaceBody (widthCandidate91 rows).surfaceBody
      ⟨"vmasked_fill_5","candidate_vmasked_fill_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal91 rest rows s limits cap_vgt cap_vsoftmax_backward_data_1 fit (fit.trans cap_vmasked_fill_5)
  have rightSafe := safeCandidate91 rest rows t limits cap_candidate_vgt cap_candidate_vsoftmax_backward_data_1 fit (fit.trans cap_candidate_vmasked_fill_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal91 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate91 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmasked_fill_5" i=b.mem "candidate_vmasked_fill_5" i
    rw [ha,hb]
    exact values91 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal91 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate91 rest rows t r i outside

theorem pairedStage91 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vgt : 16384 ≤ limits "vgt") (cap_vsoftmax_backward_data_1 : 131072 ≤ limits "vsoftmax_backward_data_1") (cap_candidate_vgt : 16384 ≤ limits "candidate_vgt") (cap_candidate_vsoftmax_backward_data_1 : 131072 ≤ limits "candidate_vsoftmax_backward_data_1") (cap_vmasked_fill_5 : 131072 ≤ limits "vmasked_fill_5") (cap_candidate_vmasked_fill_5 : 131072 ≤ limits "candidate_vmasked_fill_5") (same0 : ∀ off, off < 16384 → s.mem "vgt" off = t.mem "candidate_vgt" off) (same1 : ∀ off, off < 131072 → s.mem "vsoftmax_backward_data_1" off = t.mem "candidate_vsoftmax_backward_data_1" off) :
    ∃ a b, StageResult (model rest) limits original91.surfaceBody candidate91.surfaceBody written91 s t a b := by
  simpa only [widthOriginal91_exact,widthCandidate91_exact,written91] using
    pairedAt91 rest limits s t 131072 (Nat.le_refl _) cap_vgt cap_vsoftmax_backward_data_1 cap_candidate_vgt cap_candidate_vsoftmax_backward_data_1 cap_vmasked_fill_5 cap_candidate_vmasked_fill_5 same0 same1

#axiomsClean pairedAt91

#axiomsClean pairedStage91
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
