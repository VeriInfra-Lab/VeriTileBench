import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dq.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal24 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vbmm_3_ptr : RegionName := "vbmm_3"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vbmm_3_ptr) + ((((z / $(192)) % $(4)) * $(24576)) + (((z / $(768)) % $(128)) * $(192)) + (z % $(192))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthOriginal24_exact : widthOriginal24 98304=original24 := rfl

def runOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal24 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 98304≤b "vbmm_3") (fit : rows≤98304) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthOriginal24 rows).surfaceBody s := by
  simp [widthOriginal24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runOriginal24 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal24]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeOriginal24
#axiomsClean frameOriginal24

def widthCandidate24 (rows : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vbmm_3_ptr) + ((((z / $(192)) % $(4)) * $(24576)) + (((z / $(768)) % $(128)) * $(192)) + (z % $(192))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out_ptr) + z, value)
  }

theorem widthCandidate24_exact : widthCandidate24 98304=candidate24 := rfl

def runCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate24 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 98304≤b "candidate_vbmm_3") (fit : rows≤98304) (out : rows≤b "out") :
    Safety.traceSafeList (model rest) b (widthCandidate24 rows).surfaceBody s := by
  simp [widthCandidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"out" ∨ rows ≤ i) :
    (runCandidate24 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate24]
  exact DenseRoundtrip.dense_frame rows "out" _ _ r i outside

#axiomsClean safeCandidate24
#axiomsClean frameCandidate24

theorem values24 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤98304)
    (same0 : ∀ off, off<98304 → s.mem "vbmm_3" off=t.mem "candidate_vbmm_3" off)
    (j : Fin rows) :
    (runOriginal24 rest rows s).val.mem "out" j.val =
      (runCandidate24 rest rows t).val.mem "out" j.val := by
  have inside := j.isLt
  simp only [runOriginal24,runCandidate24]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ inside,
      PointwiseScratch.dense_at rows "out" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values24

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written24 : RegionPair := ⟨"out","out",98304⟩

attribute [local irreducible] runOriginal24 runCandidate24 in
theorem pairedAt24 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 98304) (cap_vbmm_3 : 98304 ≤ limits "vbmm_3") (cap_candidate_vbmm_3 : 98304 ≤ limits "candidate_vbmm_3") (cap_out : 98304 ≤ limits "out") (same0 : ∀ off, off < 98304 → s.mem "vbmm_3" off = t.mem "candidate_vbmm_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal24 rows).surfaceBody (widthCandidate24 rows).surfaceBody
      ⟨"out","out",rows⟩ s t a b := by
  have leftSafe := safeOriginal24 rest rows s limits cap_vbmm_3 fit (fit.trans cap_out)
  have rightSafe := safeCandidate24 rest rows t limits cap_candidate_vbmm_3 fit (fit.trans cap_out)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal24 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate24 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "out" i=b.mem "out" i
    rw [ha,hb]
    exact values24 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal24 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate24 rest rows t r i outside

theorem pairedStage24 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_3 : 98304 ≤ limits "vbmm_3") (cap_candidate_vbmm_3 : 98304 ≤ limits "candidate_vbmm_3") (cap_out : 98304 ≤ limits "out") (same0 : ∀ off, off < 98304 → s.mem "vbmm_3" off = t.mem "candidate_vbmm_3" off) :
    ∃ a b, StageResult (model rest) limits original24.surfaceBody candidate24.surfaceBody written24 s t a b := by
  simpa only [widthOriginal24_exact,widthCandidate24_exact,written24] using
    pairedAt24 rest limits s t 98304 (Nat.le_refl _) cap_vbmm_3 cap_candidate_vbmm_3 cap_out same0

#axiomsClean pairedAt24

#axiomsClean pairedStage24
end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
