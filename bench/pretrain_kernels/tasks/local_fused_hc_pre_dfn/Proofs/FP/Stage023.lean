import bench.pretrain_kernels.tasks.local_fused_hc_pre_dfn.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal23 (rows : Nat) : ComputeKernel :=
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vadd_5_ptr : RegionName := "vadd_5"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = (tl.load($(vslice_backward_ptr) + ((((r23_z / $(32768)) % $(2)) * $(32768)) + (((r23_z / $(8)) % $(4096)) * $(8)) + (r23_z % $(8))), dtype=tl.float32) + tl.load($(vslice_backward_1_ptr) + ((((r23_z / $(32768)) % $(2)) * $(32768)) + (((r23_z / $(8)) % $(4096)) * $(8)) + (r23_z % $(8))), dtype=tl.float32))
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(vadd_5_ptr) + r23_z, r23_value)
  }

theorem widthOriginal23_exact : widthOriginal23 65536=original23 := rfl

def runOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal23 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vslice_backward") (lower1 : 65536≤b "vslice_backward_1") (fit : rows≤65536) (out : rows≤b "vadd_5") :
    Safety.traceSafeList (model rest) b (widthOriginal23 rows).surfaceBody s := by
  simp [widthOriginal23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal23 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_5" ∨ rows ≤ i) :
    (runOriginal23 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal23]
  exact DenseRoundtrip.dense_frame rows "vadd_5" _ _ r i outside

#axiomsClean safeOriginal23
#axiomsClean frameOriginal23

def widthCandidate23 (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = (tl.load($(candidate_vslice_backward_ptr) + ((((r23_z / $(32768)) % $(2)) * $(32768)) + (((r23_z / $(8)) % $(4096)) * $(8)) + (r23_z % $(8))), dtype=tl.float32) + tl.load($(candidate_vslice_backward_1_ptr) + ((((r23_z / $(32768)) % $(2)) * $(32768)) + (((r23_z / $(8)) % $(4096)) * $(8)) + (r23_z % $(8))), dtype=tl.float32))
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(candidate_vadd_5_ptr) + r23_z, r23_value)
  }

theorem widthCandidate23_exact : widthCandidate23 65536=candidate23 := rfl

def runCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate23 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vslice_backward") (lower1 : 65536≤b "candidate_vslice_backward_1") (fit : rows≤65536) (out : rows≤b "candidate_vadd_5") :
    Safety.traceSafeList (model rest) b (widthCandidate23 rows).surfaceBody s := by
  simp [widthCandidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate23 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_5" ∨ rows ≤ i) :
    (runCandidate23 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate23]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_5" _ _ r i outside

#axiomsClean safeCandidate23
#axiomsClean frameCandidate23

theorem values23 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vslice_backward" off=t.mem "candidate_vslice_backward" off) (same1 : ∀ off, off<65536 → s.mem "vslice_backward_1" off=t.mem "candidate_vslice_backward_1" off)
    (j : Fin rows) :
    (runOriginal23 rest rows s).val.mem "vadd_5" j.val =
      (runCandidate23 rest rows t).val.mem "candidate_vadd_5" j.val := by
  have inside := j.isLt
  simp only [runOriginal23,runCandidate23]
  rw [PointwiseScratch.dense_at rows "vadd_5" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_5" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values23

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written23 : RegionPair := ⟨"vadd_5","candidate_vadd_5",65536⟩

attribute [local irreducible] runOriginal23 runCandidate23 in
theorem pairedAt23 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vslice_backward : 65536 ≤ limits "vslice_backward") (cap_vslice_backward_1 : 65536 ≤ limits "vslice_backward_1") (cap_candidate_vslice_backward : 65536 ≤ limits "candidate_vslice_backward") (cap_candidate_vslice_backward_1 : 65536 ≤ limits "candidate_vslice_backward_1") (cap_vadd_5 : 65536 ≤ limits "vadd_5") (cap_candidate_vadd_5 : 65536 ≤ limits "candidate_vadd_5") (same0 : ∀ off, off < 65536 → s.mem "vslice_backward" off = t.mem "candidate_vslice_backward" off) (same1 : ∀ off, off < 65536 → s.mem "vslice_backward_1" off = t.mem "candidate_vslice_backward_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal23 rows).surfaceBody (widthCandidate23 rows).surfaceBody
      ⟨"vadd_5","candidate_vadd_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal23 rest rows s limits cap_vslice_backward cap_vslice_backward_1 fit (fit.trans cap_vadd_5)
  have rightSafe := safeCandidate23 rest rows t limits cap_candidate_vslice_backward cap_candidate_vslice_backward_1 fit (fit.trans cap_candidate_vadd_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal23 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate23 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_5" i=b.mem "candidate_vadd_5" i
    rw [ha,hb]
    exact values23 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal23 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate23 rest rows t r i outside

theorem pairedStage23 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vslice_backward : 65536 ≤ limits "vslice_backward") (cap_vslice_backward_1 : 65536 ≤ limits "vslice_backward_1") (cap_candidate_vslice_backward : 65536 ≤ limits "candidate_vslice_backward") (cap_candidate_vslice_backward_1 : 65536 ≤ limits "candidate_vslice_backward_1") (cap_vadd_5 : 65536 ≤ limits "vadd_5") (cap_candidate_vadd_5 : 65536 ≤ limits "candidate_vadd_5") (same0 : ∀ off, off < 65536 → s.mem "vslice_backward" off = t.mem "candidate_vslice_backward" off) (same1 : ∀ off, off < 65536 → s.mem "vslice_backward_1" off = t.mem "candidate_vslice_backward_1" off) :
    ∃ a b, StageResult (model rest) limits original23.surfaceBody candidate23.surfaceBody written23 s t a b := by
  simpa only [widthOriginal23_exact,widthCandidate23_exact,written23] using
    pairedAt23 rest limits s t 65536 (Nat.le_refl _) cap_vslice_backward cap_vslice_backward_1 cap_candidate_vslice_backward cap_candidate_vslice_backward_1 cap_vadd_5 cap_candidate_vadd_5 same0 same1

#axiomsClean pairedAt23

#axiomsClean pairedStage23
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
