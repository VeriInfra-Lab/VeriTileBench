import bench.pretrain_kernels.tasks.local_fused_hc_head_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal9 (rows : Nat) : ComputeKernel :=
  let vmul_2_ptr : RegionName := "vmul_2"
  let vadd_1_ptr : RegionName := "vadd_1"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = (tl.load($(vmul_2_ptr) + ((((r9_z / $(16384)) % $(2)) * $(16384)) + (((r9_z / $(4)) % $(4096)) * $(4)) + (r9_z % $(4))), dtype=tl.float32) + -1.0986122886681098)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(vadd_1_ptr) + r9_z, r9_value)
  }

theorem widthOriginal9_exact : widthOriginal9 32768=original9 := rfl

def runOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "vmul_2") (fit : rows≤32768) (out : rows≤b "vadd_1") :
    Safety.traceSafeList (model rest) b (widthOriginal9 rows).surfaceBody s := by
  simp [widthOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_1" ∨ rows ≤ i) :
    (runOriginal9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal9]
  exact DenseRoundtrip.dense_frame rows "vadd_1" _ _ r i outside

#axiomsClean safeOriginal9
#axiomsClean frameOriginal9

def widthCandidate9 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  triton {
    r9_z = tl.arange($(rows))
    r9_value = (tl.load($(candidate_vmul_2_ptr) + ((((r9_z / $(16384)) % $(2)) * $(16384)) + (((r9_z / $(4)) % $(4096)) * $(4)) + (r9_z % $(4))), dtype=tl.float32) + -1.0986122886681098)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(candidate_vadd_1_ptr) + r9_z, r9_value)
  }

theorem widthCandidate9_exact : widthCandidate9 32768=candidate9 := rfl

def runCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "candidate_vmul_2") (fit : rows≤32768) (out : rows≤b "candidate_vadd_1") :
    Safety.traceSafeList (model rest) b (widthCandidate9 rows).surfaceBody s := by
  simp [widthCandidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate9 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_1" ∨ rows ≤ i) :
    (runCandidate9 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate9]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_1" _ _ r i outside

#axiomsClean safeCandidate9
#axiomsClean frameCandidate9

theorem values9 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤32768)
    (same0 : ∀ off, off<32768 → s.mem "vmul_2" off=t.mem "candidate_vmul_2" off)
    (j : Fin rows) :
    (runOriginal9 rest rows s).val.mem "vadd_1" j.val =
      (runCandidate9 rest rows t).val.mem "candidate_vadd_1" j.val := by
  have inside := j.isLt
  simp only [runOriginal9,runCandidate9]
  rw [PointwiseScratch.dense_at rows "vadd_1" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_1" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values9

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written9 : RegionPair := ⟨"vadd_1","candidate_vadd_1",32768⟩

attribute [local irreducible] runOriginal9 runCandidate9 in
theorem pairedAt9 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32768) (cap_vmul_2 : 32768 ≤ limits "vmul_2") (cap_candidate_vmul_2 : 32768 ≤ limits "candidate_vmul_2") (cap_vadd_1 : 32768 ≤ limits "vadd_1") (cap_candidate_vadd_1 : 32768 ≤ limits "candidate_vadd_1") (same0 : ∀ off, off < 32768 → s.mem "vmul_2" off = t.mem "candidate_vmul_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal9 rows).surfaceBody (widthCandidate9 rows).surfaceBody
      ⟨"vadd_1","candidate_vadd_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal9 rest rows s limits cap_vmul_2 fit (fit.trans cap_vadd_1)
  have rightSafe := safeCandidate9 rest rows t limits cap_candidate_vmul_2 fit (fit.trans cap_candidate_vadd_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal9 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate9 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_1" i=b.mem "candidate_vadd_1" i
    rw [ha,hb]
    exact values9 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal9 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate9 rest rows t r i outside

theorem pairedStage9 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_2 : 32768 ≤ limits "vmul_2") (cap_candidate_vmul_2 : 32768 ≤ limits "candidate_vmul_2") (cap_vadd_1 : 32768 ≤ limits "vadd_1") (cap_candidate_vadd_1 : 32768 ≤ limits "candidate_vadd_1") (same0 : ∀ off, off < 32768 → s.mem "vmul_2" off = t.mem "candidate_vmul_2" off) :
    ∃ a b, StageResult (model rest) limits original9.surfaceBody candidate9.surfaceBody written9 s t a b := by
  simpa only [widthOriginal9_exact,widthCandidate9_exact,written9] using
    pairedAt9 rest limits s t 32768 (Nat.le_refl _) cap_vmul_2 cap_candidate_vmul_2 cap_vadd_1 cap_candidate_vadd_1 same0

#axiomsClean pairedAt9

#axiomsClean pairedStage9
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
