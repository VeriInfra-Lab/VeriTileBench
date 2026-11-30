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

def widthOriginal70 (rows : Nat) : ComputeKernel :=
  let vmul_20_ptr : RegionName := "vmul_20"
  let vgt_1_ptr : RegionName := "vgt_1"
  let vmasked_fill_3_ptr : RegionName := "vmasked_fill_3"
  triton {
    r70_z = tl.arange($(rows))
    r70_value = tl.where(tl.load($(vgt_1_ptr) + ((((r70_z / $(128)) % $(128)) * $(128)) + (r70_z % $(128))), dtype=tl.int1), -inf, tl.load($(vmul_20_ptr) + ((((r70_z / $(16384)) % $(8)) * $(16384)) + (((r70_z / $(128)) % $(128)) * $(128)) + (r70_z % $(128))), dtype=tl.float32))
    r70_value = r70_value.to(tl.float32)
    r70_value = tl.broadcast_to(r70_value, [$(rows)])
    tl.store($(vmasked_fill_3_ptr) + r70_z, r70_value)
  }

theorem widthOriginal70_exact : widthOriginal70 131072=original70 := rfl

def runOriginal70 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal70 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal70,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal70 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vgt_1") (lower1 : 131072≤b "vmul_20") (fit : rows≤131072) (out : rows≤b "vmasked_fill_3") :
    Safety.traceSafeList (model rest) b (widthOriginal70 rows).surfaceBody s := by
  simp [widthOriginal70,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal70 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmasked_fill_3" ∨ rows ≤ i) :
    (runOriginal70 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal70]
  exact DenseRoundtrip.dense_frame rows "vmasked_fill_3" _ _ r i outside

#axiomsClean safeOriginal70
#axiomsClean frameOriginal70

def widthCandidate70 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_20_ptr : RegionName := "candidate_vmul_20"
  let candidate_vgt_1_ptr : RegionName := "candidate_vgt_1"
  let candidate_vmasked_fill_3_ptr : RegionName := "candidate_vmasked_fill_3"
  triton {
    r70_z = tl.arange($(rows))
    r70_value = tl.where(tl.load($(candidate_vgt_1_ptr) + ((((r70_z / $(128)) % $(128)) * $(128)) + (r70_z % $(128))), dtype=tl.int1), -inf, tl.load($(candidate_vmul_20_ptr) + ((((r70_z / $(16384)) % $(8)) * $(16384)) + (((r70_z / $(128)) % $(128)) * $(128)) + (r70_z % $(128))), dtype=tl.float32))
    r70_value = r70_value.to(tl.float32)
    r70_value = tl.broadcast_to(r70_value, [$(rows)])
    tl.store($(candidate_vmasked_fill_3_ptr) + r70_z, r70_value)
  }

theorem widthCandidate70_exact : widthCandidate70 131072=candidate70 := rfl

def runCandidate70 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate70 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate70,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate70 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vgt_1") (lower1 : 131072≤b "candidate_vmul_20") (fit : rows≤131072) (out : rows≤b "candidate_vmasked_fill_3") :
    Safety.traceSafeList (model rest) b (widthCandidate70 rows).surfaceBody s := by
  simp [widthCandidate70,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate70 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmasked_fill_3" ∨ rows ≤ i) :
    (runCandidate70 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate70]
  exact DenseRoundtrip.dense_frame rows "candidate_vmasked_fill_3" _ _ r i outside

#axiomsClean safeCandidate70
#axiomsClean frameCandidate70

theorem values70 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<16384 → s.mem "vgt_1" off=t.mem "candidate_vgt_1" off) (same1 : ∀ off, off<131072 → s.mem "vmul_20" off=t.mem "candidate_vmul_20" off)
    (j : Fin rows) :
    (runOriginal70 rest rows s).val.mem "vmasked_fill_3" j.val =
      (runCandidate70 rest rows t).val.mem "candidate_vmasked_fill_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal70,runCandidate70]
  rw [PointwiseScratch.dense_at rows "vmasked_fill_3" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmasked_fill_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values70

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written70 : RegionPair := ⟨"vmasked_fill_3","candidate_vmasked_fill_3",131072⟩

attribute [local irreducible] runOriginal70 runCandidate70 in
theorem pairedAt70 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vgt_1 : 16384 ≤ limits "vgt_1") (cap_vmul_20 : 131072 ≤ limits "vmul_20") (cap_candidate_vgt_1 : 16384 ≤ limits "candidate_vgt_1") (cap_candidate_vmul_20 : 131072 ≤ limits "candidate_vmul_20") (cap_vmasked_fill_3 : 131072 ≤ limits "vmasked_fill_3") (cap_candidate_vmasked_fill_3 : 131072 ≤ limits "candidate_vmasked_fill_3") (same0 : ∀ off, off < 16384 → s.mem "vgt_1" off = t.mem "candidate_vgt_1" off) (same1 : ∀ off, off < 131072 → s.mem "vmul_20" off = t.mem "candidate_vmul_20" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal70 rows).surfaceBody (widthCandidate70 rows).surfaceBody
      ⟨"vmasked_fill_3","candidate_vmasked_fill_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal70 rest rows s limits cap_vgt_1 cap_vmul_20 fit (fit.trans cap_vmasked_fill_3)
  have rightSafe := safeCandidate70 rest rows t limits cap_candidate_vgt_1 cap_candidate_vmul_20 fit (fit.trans cap_candidate_vmasked_fill_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal70 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate70 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmasked_fill_3" i=b.mem "candidate_vmasked_fill_3" i
    rw [ha,hb]
    exact values70 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal70 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate70 rest rows t r i outside

theorem pairedStage70 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vgt_1 : 16384 ≤ limits "vgt_1") (cap_vmul_20 : 131072 ≤ limits "vmul_20") (cap_candidate_vgt_1 : 16384 ≤ limits "candidate_vgt_1") (cap_candidate_vmul_20 : 131072 ≤ limits "candidate_vmul_20") (cap_vmasked_fill_3 : 131072 ≤ limits "vmasked_fill_3") (cap_candidate_vmasked_fill_3 : 131072 ≤ limits "candidate_vmasked_fill_3") (same0 : ∀ off, off < 16384 → s.mem "vgt_1" off = t.mem "candidate_vgt_1" off) (same1 : ∀ off, off < 131072 → s.mem "vmul_20" off = t.mem "candidate_vmul_20" off) :
    ∃ a b, StageResult (model rest) limits original70.surfaceBody candidate70.surfaceBody written70 s t a b := by
  simpa only [widthOriginal70_exact,widthCandidate70_exact,written70] using
    pairedAt70 rest limits s t 131072 (Nat.le_refl _) cap_vgt_1 cap_vmul_20 cap_candidate_vgt_1 cap_candidate_vmul_20 cap_vmasked_fill_3 cap_candidate_vmasked_fill_3 same0 same1

#axiomsClean pairedAt70

#axiomsClean pairedStage70
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
