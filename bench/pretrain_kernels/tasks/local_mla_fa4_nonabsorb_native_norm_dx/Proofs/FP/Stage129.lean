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

def widthOriginal129 (rows : Nat) : ComputeKernel :=
  let vselect_backward_ptr : RegionName := "vselect_backward"
  let vto_copy_32_ptr : RegionName := "vto_copy_32"
  triton {
    r129_z = tl.arange($(rows))
    r129_value = tl.load($(vselect_backward_ptr) + ((((r129_z / $(32768)) % $(2)) * $(32768)) + (((r129_z / $(256)) % $(128)) * $(256)) + (r129_z % $(256))), dtype=tl.bfloat16)
    r129_value = r129_value.to(tl.float32)
    r129_value = tl.broadcast_to(r129_value, [$(rows)])
    tl.store($(vto_copy_32_ptr) + r129_z, r129_value)
  }

theorem widthOriginal129_exact : widthOriginal129 65536=original129 := rfl

def runOriginal129 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal129 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal129,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal129 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vselect_backward") (fit : rows≤65536) (out : rows≤b "vto_copy_32") :
    Safety.traceSafeList (model rest) b (widthOriginal129 rows).surfaceBody s := by
  simp [widthOriginal129,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal129 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_32" ∨ rows ≤ i) :
    (runOriginal129 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal129]
  exact DenseRoundtrip.dense_frame rows "vto_copy_32" _ _ r i outside

#axiomsClean safeOriginal129
#axiomsClean frameOriginal129

def widthCandidate129 (rows : Nat) : ComputeKernel :=
  let candidate_vselect_backward_ptr : RegionName := "candidate_vselect_backward"
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  triton {
    r129_z = tl.arange($(rows))
    r129_value = tl.load($(candidate_vselect_backward_ptr) + ((((r129_z / $(32768)) % $(2)) * $(32768)) + (((r129_z / $(256)) % $(128)) * $(256)) + (r129_z % $(256))), dtype=tl.bfloat16)
    r129_value = r129_value.to(tl.float32)
    r129_value = tl.broadcast_to(r129_value, [$(rows)])
    tl.store($(candidate_vto_copy_32_ptr) + r129_z, r129_value)
  }

theorem widthCandidate129_exact : widthCandidate129 65536=candidate129 := rfl

def runCandidate129 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate129 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate129,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate129 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vselect_backward") (fit : rows≤65536) (out : rows≤b "candidate_vto_copy_32") :
    Safety.traceSafeList (model rest) b (widthCandidate129 rows).surfaceBody s := by
  simp [widthCandidate129,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate129 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_32" ∨ rows ≤ i) :
    (runCandidate129 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate129]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_32" _ _ r i outside

#axiomsClean safeCandidate129
#axiomsClean frameCandidate129

theorem values129 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vselect_backward" off=t.mem "candidate_vselect_backward" off)
    (j : Fin rows) :
    (runOriginal129 rest rows s).val.mem "vto_copy_32" j.val =
      (runCandidate129 rest rows t).val.mem "candidate_vto_copy_32" j.val := by
  have inside := j.isLt
  simp only [runOriginal129,runCandidate129]
  rw [PointwiseScratch.dense_at rows "vto_copy_32" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_32" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values129

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written129 : RegionPair := ⟨"vto_copy_32","candidate_vto_copy_32",65536⟩

attribute [local irreducible] runOriginal129 runCandidate129 in
theorem pairedAt129 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vselect_backward : 65536 ≤ limits "vselect_backward") (cap_candidate_vselect_backward : 65536 ≤ limits "candidate_vselect_backward") (cap_vto_copy_32 : 65536 ≤ limits "vto_copy_32") (cap_candidate_vto_copy_32 : 65536 ≤ limits "candidate_vto_copy_32") (same0 : ∀ off, off < 65536 → s.mem "vselect_backward" off = t.mem "candidate_vselect_backward" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal129 rows).surfaceBody (widthCandidate129 rows).surfaceBody
      ⟨"vto_copy_32","candidate_vto_copy_32",rows⟩ s t a b := by
  have leftSafe := safeOriginal129 rest rows s limits cap_vselect_backward fit (fit.trans cap_vto_copy_32)
  have rightSafe := safeCandidate129 rest rows t limits cap_candidate_vselect_backward fit (fit.trans cap_candidate_vto_copy_32)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal129 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate129 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_32" i=b.mem "candidate_vto_copy_32" i
    rw [ha,hb]
    exact values129 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal129 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate129 rest rows t r i outside

theorem pairedStage129 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vselect_backward : 65536 ≤ limits "vselect_backward") (cap_candidate_vselect_backward : 65536 ≤ limits "candidate_vselect_backward") (cap_vto_copy_32 : 65536 ≤ limits "vto_copy_32") (cap_candidate_vto_copy_32 : 65536 ≤ limits "candidate_vto_copy_32") (same0 : ∀ off, off < 65536 → s.mem "vselect_backward" off = t.mem "candidate_vselect_backward" off) :
    ∃ a b, StageResult (model rest) limits original129.surfaceBody candidate129.surfaceBody written129 s t a b := by
  simpa only [widthOriginal129_exact,widthCandidate129_exact,written129] using
    pairedAt129 rest limits s t 65536 (Nat.le_refl _) cap_vselect_backward cap_candidate_vselect_backward cap_vto_copy_32 cap_candidate_vto_copy_32 same0

#axiomsClean pairedAt129

#axiomsClean pairedStage129
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
