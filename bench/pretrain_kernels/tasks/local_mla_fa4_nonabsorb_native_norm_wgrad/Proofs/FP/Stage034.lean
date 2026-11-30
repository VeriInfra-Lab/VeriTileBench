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

def widthOriginal34 (rows : Nat) : ComputeKernel :=
  let vmul_10_ptr : RegionName := "vmul_10"
  let vto_copy_20_ptr : RegionName := "vto_copy_20"
  triton {
    r34_z = tl.arange($(rows))
    r34_value = tl.load($(vmul_10_ptr) + ((((r34_z / $(32768)) % $(2)) * $(32768)) + (((r34_z / $(256)) % $(128)) * $(256)) + (r34_z % $(256))), dtype=tl.float32)
    r34_value = r34_value.to(tl.bfloat16)
    r34_value = tl.broadcast_to(r34_value, [$(rows)])
    tl.store($(vto_copy_20_ptr) + r34_z, r34_value)
  }

theorem widthOriginal34_exact : widthOriginal34 65536=original34 := rfl

def runOriginal34 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal34 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal34 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_10") (fit : rows≤65536) (out : rows≤b "vto_copy_20") :
    Safety.traceSafeList (model rest) b (widthOriginal34 rows).surfaceBody s := by
  simp [widthOriginal34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal34 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_20" ∨ rows ≤ i) :
    (runOriginal34 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal34]
  exact DenseRoundtrip.dense_frame rows "vto_copy_20" _ _ r i outside

#axiomsClean safeOriginal34
#axiomsClean frameOriginal34

def widthCandidate34 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  triton {
    r34_z = tl.arange($(rows))
    r34_value = tl.load($(candidate_vmul_10_ptr) + ((((r34_z / $(32768)) % $(2)) * $(32768)) + (((r34_z / $(256)) % $(128)) * $(256)) + (r34_z % $(256))), dtype=tl.float32)
    r34_value = r34_value.to(tl.bfloat16)
    r34_value = tl.broadcast_to(r34_value, [$(rows)])
    tl.store($(candidate_vto_copy_20_ptr) + r34_z, r34_value)
  }

theorem widthCandidate34_exact : widthCandidate34 65536=candidate34 := rfl

def runCandidate34 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate34 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate34 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_10") (fit : rows≤65536) (out : rows≤b "candidate_vto_copy_20") :
    Safety.traceSafeList (model rest) b (widthCandidate34 rows).surfaceBody s := by
  simp [widthCandidate34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate34 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_20" ∨ rows ≤ i) :
    (runCandidate34 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate34]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_20" _ _ r i outside

#axiomsClean safeCandidate34
#axiomsClean frameCandidate34

theorem values34 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_10" off=t.mem "candidate_vmul_10" off)
    (j : Fin rows) :
    (runOriginal34 rest rows s).val.mem "vto_copy_20" j.val =
      (runCandidate34 rest rows t).val.mem "candidate_vto_copy_20" j.val := by
  have inside := j.isLt
  simp only [runOriginal34,runCandidate34]
  rw [PointwiseScratch.dense_at rows "vto_copy_20" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_20" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values34

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written34 : RegionPair := ⟨"vto_copy_20","candidate_vto_copy_20",65536⟩

attribute [local irreducible] runOriginal34 runCandidate34 in
theorem pairedAt34 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_10 : 65536 ≤ limits "vmul_10") (cap_candidate_vmul_10 : 65536 ≤ limits "candidate_vmul_10") (cap_vto_copy_20 : 65536 ≤ limits "vto_copy_20") (cap_candidate_vto_copy_20 : 65536 ≤ limits "candidate_vto_copy_20") (same0 : ∀ off, off < 65536 → s.mem "vmul_10" off = t.mem "candidate_vmul_10" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal34 rows).surfaceBody (widthCandidate34 rows).surfaceBody
      ⟨"vto_copy_20","candidate_vto_copy_20",rows⟩ s t a b := by
  have leftSafe := safeOriginal34 rest rows s limits cap_vmul_10 fit (fit.trans cap_vto_copy_20)
  have rightSafe := safeCandidate34 rest rows t limits cap_candidate_vmul_10 fit (fit.trans cap_candidate_vto_copy_20)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal34 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate34 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_20" i=b.mem "candidate_vto_copy_20" i
    rw [ha,hb]
    exact values34 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal34 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate34 rest rows t r i outside

theorem pairedStage34 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_10 : 65536 ≤ limits "vmul_10") (cap_candidate_vmul_10 : 65536 ≤ limits "candidate_vmul_10") (cap_vto_copy_20 : 65536 ≤ limits "vto_copy_20") (cap_candidate_vto_copy_20 : 65536 ≤ limits "candidate_vto_copy_20") (same0 : ∀ off, off < 65536 → s.mem "vmul_10" off = t.mem "candidate_vmul_10" off) :
    ∃ a b, StageResult (model rest) limits original34.surfaceBody candidate34.surfaceBody written34 s t a b := by
  simpa only [widthOriginal34_exact,widthCandidate34_exact,written34] using
    pairedAt34 rest limits s t 65536 (Nat.le_refl _) cap_vmul_10 cap_candidate_vmul_10 cap_vto_copy_20 cap_candidate_vto_copy_20 same0

#axiomsClean pairedAt34

#axiomsClean pairedStage34
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
