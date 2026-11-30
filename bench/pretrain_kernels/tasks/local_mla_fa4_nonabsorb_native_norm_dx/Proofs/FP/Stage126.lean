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

def widthOriginal126 (rows : Nat) : ComputeKernel :=
  let vadd_15_ptr : RegionName := "vadd_15"
  let vslice_backward_9_ptr : RegionName := "vslice_backward_9"
  triton {
    r126_z = tl.arange($(rows))
    r126_value = tl.where((((r126_z % $(64)) >= $(0)) & ((r126_z % $(64)) < $(64)) & (((r126_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(vadd_15_ptr) + ((((r126_z / $(65536)) % $(2)) * $(32768)) + (((r126_z / $(8192)) % $(8)) * $(4096)) + (((r126_z / $(64)) % $(128)) * $(32)) + ((((r126_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r126_value = r126_value.to(tl.bfloat16)
    r126_value = tl.broadcast_to(r126_value, [$(rows)])
    tl.store($(vslice_backward_9_ptr) + r126_z, r126_value)
  }

theorem widthOriginal126_exact : widthOriginal126 131072=original126 := rfl

def runOriginal126 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal126 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal126,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal126 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vadd_15") (fit : rows≤131072) (out : rows≤b "vslice_backward_9") :
    Safety.traceSafeList (model rest) b (widthOriginal126 rows).surfaceBody s := by
  simp [widthOriginal126,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal126 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vslice_backward_9" ∨ rows ≤ i) :
    (runOriginal126 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal126]
  exact DenseRoundtrip.dense_frame rows "vslice_backward_9" _ _ r i outside

#axiomsClean safeOriginal126
#axiomsClean frameOriginal126

def widthCandidate126 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_15_ptr : RegionName := "candidate_vadd_15"
  let candidate_vslice_backward_9_ptr : RegionName := "candidate_vslice_backward_9"
  triton {
    r126_z = tl.arange($(rows))
    r126_value = tl.where((((r126_z % $(64)) >= $(0)) & ((r126_z % $(64)) < $(64)) & (((r126_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_15_ptr) + ((((r126_z / $(65536)) % $(2)) * $(32768)) + (((r126_z / $(8192)) % $(8)) * $(4096)) + (((r126_z / $(64)) % $(128)) * $(32)) + ((((r126_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r126_value = r126_value.to(tl.bfloat16)
    r126_value = tl.broadcast_to(r126_value, [$(rows)])
    tl.store($(candidate_vslice_backward_9_ptr) + r126_z, r126_value)
  }

theorem widthCandidate126_exact : widthCandidate126 131072=candidate126 := rfl

def runCandidate126 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate126 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate126,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate126 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vadd_15") (fit : rows≤131072) (out : rows≤b "candidate_vslice_backward_9") :
    Safety.traceSafeList (model rest) b (widthCandidate126 rows).surfaceBody s := by
  simp [widthCandidate126,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate126 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vslice_backward_9" ∨ rows ≤ i) :
    (runCandidate126 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate126]
  exact DenseRoundtrip.dense_frame rows "candidate_vslice_backward_9" _ _ r i outside

#axiomsClean safeCandidate126
#axiomsClean frameCandidate126

theorem values126 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<65536 → s.mem "vadd_15" off=t.mem "candidate_vadd_15" off)
    (j : Fin rows) :
    (runOriginal126 rest rows s).val.mem "vslice_backward_9" j.val =
      (runCandidate126 rest rows t).val.mem "candidate_vslice_backward_9" j.val := by
  have inside := j.isLt
  simp only [runOriginal126,runCandidate126]
  rw [PointwiseScratch.dense_at rows "vslice_backward_9" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vslice_backward_9" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values126

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written126 : RegionPair := ⟨"vslice_backward_9","candidate_vslice_backward_9",131072⟩

attribute [local irreducible] runOriginal126 runCandidate126 in
theorem pairedAt126 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vadd_15 : 65536 ≤ limits "vadd_15") (cap_candidate_vadd_15 : 65536 ≤ limits "candidate_vadd_15") (cap_vslice_backward_9 : 131072 ≤ limits "vslice_backward_9") (cap_candidate_vslice_backward_9 : 131072 ≤ limits "candidate_vslice_backward_9") (same0 : ∀ off, off < 65536 → s.mem "vadd_15" off = t.mem "candidate_vadd_15" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal126 rows).surfaceBody (widthCandidate126 rows).surfaceBody
      ⟨"vslice_backward_9","candidate_vslice_backward_9",rows⟩ s t a b := by
  have leftSafe := safeOriginal126 rest rows s limits cap_vadd_15 fit (fit.trans cap_vslice_backward_9)
  have rightSafe := safeCandidate126 rest rows t limits cap_candidate_vadd_15 fit (fit.trans cap_candidate_vslice_backward_9)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal126 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate126 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vslice_backward_9" i=b.mem "candidate_vslice_backward_9" i
    rw [ha,hb]
    exact values126 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal126 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate126 rest rows t r i outside

theorem pairedStage126 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_15 : 65536 ≤ limits "vadd_15") (cap_candidate_vadd_15 : 65536 ≤ limits "candidate_vadd_15") (cap_vslice_backward_9 : 131072 ≤ limits "vslice_backward_9") (cap_candidate_vslice_backward_9 : 131072 ≤ limits "candidate_vslice_backward_9") (same0 : ∀ off, off < 65536 → s.mem "vadd_15" off = t.mem "candidate_vadd_15" off) :
    ∃ a b, StageResult (model rest) limits original126.surfaceBody candidate126.surfaceBody written126 s t a b := by
  simpa only [widthOriginal126_exact,widthCandidate126_exact,written126] using
    pairedAt126 rest limits s t 131072 (Nat.le_refl _) cap_vadd_15 cap_candidate_vadd_15 cap_vslice_backward_9 cap_candidate_vslice_backward_9 same0

#axiomsClean pairedAt126

#axiomsClean pairedStage126
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
