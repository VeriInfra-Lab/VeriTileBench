import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal13 (rows : Nat) : ComputeKernel :=
  let vadd_3_ptr : RegionName := "vadd_3"
  let vsigmoid_1_ptr : RegionName := "vsigmoid_1"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = tl.sigmoid(tl.load($(vadd_3_ptr) + ((((r13_z / $(32768)) % $(2)) * $(32768)) + (((r13_z / $(8)) % $(4096)) * $(8)) + (r13_z % $(8))), dtype=tl.float32))
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(vsigmoid_1_ptr) + r13_z, r13_value)
  }

theorem widthOriginal13_exact : widthOriginal13 65536=original13 := rfl

def runOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vadd_3") (fit : rows≤65536) (out : rows≤b "vsigmoid_1") :
    Safety.traceSafeList (model rest) b (widthOriginal13 rows).surfaceBody s := by
  simp [widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsigmoid_1" ∨ rows ≤ i) :
    (runOriginal13 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal13]
  exact DenseRoundtrip.dense_frame rows "vsigmoid_1" _ _ r i outside

#axiomsClean safeOriginal13
#axiomsClean frameOriginal13

def widthCandidate13 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  let candidate_vsigmoid_1_ptr : RegionName := "candidate_vsigmoid_1"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = tl.sigmoid(tl.load($(candidate_vadd_3_ptr) + ((((r13_z / $(32768)) % $(2)) * $(32768)) + (((r13_z / $(8)) % $(4096)) * $(8)) + (r13_z % $(8))), dtype=tl.float32))
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(candidate_vsigmoid_1_ptr) + r13_z, r13_value)
  }

theorem widthCandidate13_exact : widthCandidate13 65536=candidate13 := rfl

def runCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vadd_3") (fit : rows≤65536) (out : rows≤b "candidate_vsigmoid_1") :
    Safety.traceSafeList (model rest) b (widthCandidate13 rows).surfaceBody s := by
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsigmoid_1" ∨ rows ≤ i) :
    (runCandidate13 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate13]
  exact DenseRoundtrip.dense_frame rows "candidate_vsigmoid_1" _ _ r i outside

#axiomsClean safeCandidate13
#axiomsClean frameCandidate13

theorem values13 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vadd_3" off=t.mem "candidate_vadd_3" off)
    (j : Fin rows) :
    (runOriginal13 rest rows s).val.mem "vsigmoid_1" j.val =
      (runCandidate13 rest rows t).val.mem "candidate_vsigmoid_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal13,runCandidate13]
  rw [PointwiseScratch.dense_at rows "vsigmoid_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsigmoid_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values13

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written13 : RegionPair := ⟨"vsigmoid_1","candidate_vsigmoid_1",65536⟩

attribute [local irreducible] runOriginal13 runCandidate13 in
theorem pairedAt13 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vadd_3 : 65536 ≤ limits "vadd_3") (cap_candidate_vadd_3 : 65536 ≤ limits "candidate_vadd_3") (cap_vsigmoid_1 : 65536 ≤ limits "vsigmoid_1") (cap_candidate_vsigmoid_1 : 65536 ≤ limits "candidate_vsigmoid_1") (same0 : ∀ off, off < 65536 → s.mem "vadd_3" off = t.mem "candidate_vadd_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal13 rows).surfaceBody (widthCandidate13 rows).surfaceBody
      ⟨"vsigmoid_1","candidate_vsigmoid_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal13 rest rows s limits cap_vadd_3 fit (fit.trans cap_vsigmoid_1)
  have rightSafe := safeCandidate13 rest rows t limits cap_candidate_vadd_3 fit (fit.trans cap_candidate_vsigmoid_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal13 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate13 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsigmoid_1" i=b.mem "candidate_vsigmoid_1" i
    rw [ha,hb]
    exact values13 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal13 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate13 rest rows t r i outside

theorem pairedStage13 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_3 : 65536 ≤ limits "vadd_3") (cap_candidate_vadd_3 : 65536 ≤ limits "candidate_vadd_3") (cap_vsigmoid_1 : 65536 ≤ limits "vsigmoid_1") (cap_candidate_vsigmoid_1 : 65536 ≤ limits "candidate_vsigmoid_1") (same0 : ∀ off, off < 65536 → s.mem "vadd_3" off = t.mem "candidate_vadd_3" off) :
    ∃ a b, StageResult (model rest) limits original13.surfaceBody candidate13.surfaceBody written13 s t a b := by
  simpa only [widthOriginal13_exact,widthCandidate13_exact,written13] using
    pairedAt13 rest limits s t 65536 (Nat.le_refl _) cap_vadd_3 cap_candidate_vadd_3 cap_vsigmoid_1 cap_candidate_vsigmoid_1 same0

#axiomsClean pairedAt13

#axiomsClean pairedStage13
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
