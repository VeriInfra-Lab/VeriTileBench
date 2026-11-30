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

def widthOriginal162 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vadd_20_ptr : RegionName := "vadd_20"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vadd_20_ptr) + ((((z / $(65536)) % $(2)) * $(65536)) + (((z / $(512)) % $(128)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthOriginal162_exact : widthOriginal162 131072=original162 := rfl

def runOriginal162 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal162 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal162,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal162 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vadd_20") (fit : rows≤131072) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthOriginal162 rows).surfaceBody s := by
  simp [widthOriginal162,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal162 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runOriginal162 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal162]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeOriginal162
#axiomsClean frameOriginal162

def widthCandidate162 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vadd_20_ptr : RegionName := "candidate_vadd_20"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vadd_20_ptr) + ((((z / $(65536)) % $(2)) * $(65536)) + (((z / $(512)) % $(128)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate162_exact : widthCandidate162 131072=candidate162 := rfl

def runCandidate162 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate162 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate162,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate162 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vadd_20") (fit : rows≤131072) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate162 rows).surfaceBody s := by
  simp [widthCandidate162,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate162 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runCandidate162 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate162]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeCandidate162
#axiomsClean frameCandidate162

theorem values162 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vadd_20" off=t.mem "candidate_vadd_20" off)
    (j : Fin rows) :
    (runOriginal162 rest rows s).val.mem "out" j.val =
      (runCandidate162 rest rows t).val.mem "out" j.val := by
  have inside := j.isLt
  simp only [runOriginal162,runCandidate162]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ inside,
      PointwiseScratch.dense_at rows "out" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values162

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written162 : RegionPair := ⟨"out","out",131072⟩

attribute [local irreducible] runOriginal162 runCandidate162 in
theorem pairedAt162 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vadd_20 : 131072 ≤ limits "vadd_20") (cap_candidate_vadd_20 : 131072 ≤ limits "candidate_vadd_20") (cap_out : 131072 ≤ limits "out") (same0 : ∀ off, off < 131072 → s.mem "vadd_20" off = t.mem "candidate_vadd_20" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal162 rows).surfaceBody (widthCandidate162 rows).surfaceBody
      ⟨"out","out",rows⟩ s t a b := by
  have leftSafe := safeOriginal162 rest rows s limits cap_vadd_20 fit (fit.trans cap_out)
  have rightSafe := safeCandidate162 rest rows t limits cap_candidate_vadd_20 fit (fit.trans cap_out)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal162 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate162 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "out" i=b.mem "out" i
    rw [ha,hb]
    exact values162 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal162 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate162 rest rows t r i outside

theorem pairedStage162 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_20 : 131072 ≤ limits "vadd_20") (cap_candidate_vadd_20 : 131072 ≤ limits "candidate_vadd_20") (cap_out : 131072 ≤ limits "out") (same0 : ∀ off, off < 131072 → s.mem "vadd_20" off = t.mem "candidate_vadd_20" off) :
    ∃ a b, StageResult (model rest) limits original162.surfaceBody candidate162.surfaceBody written162 s t a b := by
  simpa only [widthOriginal162_exact,widthCandidate162_exact,written162] using
    pairedAt162 rest limits s t 131072 (Nat.le_refl _) cap_vadd_20 cap_candidate_vadd_20 cap_out same0

#axiomsClean pairedAt162

#axiomsClean pairedStage162
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
