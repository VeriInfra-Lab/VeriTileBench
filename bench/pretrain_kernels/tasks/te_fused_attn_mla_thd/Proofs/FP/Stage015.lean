import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal15 (rows : Nat) : ComputeKernel :=
  let vmasked_fill_2_ptr : RegionName := "vmasked_fill_2"
  let vmul_2_ptr : RegionName := "vmul_2"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = (tl.load($(vmul_2_ptr) + ((((r15_z / $(16384)) % $(4)) * $(16384)) + (((r15_z / $(128)) % $(128)) * $(128)) + (r15_z % $(128))), dtype=tl.bfloat16) + tl.load($(vmasked_fill_2_ptr) + ((((r15_z / $(128)) % $(128)) * $(128)) + (r15_z % $(128))), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(vadd_2_ptr) + r15_z, r15_value)
  }

theorem widthOriginal15_exact : widthOriginal15 65536=original15 := rfl

def runOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_2") (lower1 : 16384≤b "vmasked_fill_2") (fit : rows≤65536) (out : rows≤b "vadd_2") :
    Safety.traceSafeList (model rest) b (widthOriginal15 rows).surfaceBody s := by
  simp [widthOriginal15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd_2" ∨ rows ≤ i) :
    (runOriginal15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal15]
  exact DenseRoundtrip.dense_frame rows "vadd_2" _ _ r i outside

#axiomsClean safeOriginal15
#axiomsClean frameOriginal15

def widthCandidate15 (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_2_ptr : RegionName := "candidate_vmasked_fill_2"
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = (tl.load($(candidate_vmul_2_ptr) + ((((r15_z / $(16384)) % $(4)) * $(16384)) + (((r15_z / $(128)) % $(128)) * $(128)) + (r15_z % $(128))), dtype=tl.bfloat16) + tl.load($(candidate_vmasked_fill_2_ptr) + ((((r15_z / $(128)) % $(128)) * $(128)) + (r15_z % $(128))), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(candidate_vadd_2_ptr) + r15_z, r15_value)
  }

theorem widthCandidate15_exact : widthCandidate15 65536=candidate15 := rfl

def runCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_2") (lower1 : 16384≤b "candidate_vmasked_fill_2") (fit : rows≤65536) (out : rows≤b "candidate_vadd_2") :
    Safety.traceSafeList (model rest) b (widthCandidate15 rows).surfaceBody s := by
  simp [widthCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd_2" ∨ rows ≤ i) :
    (runCandidate15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate15]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd_2" _ _ r i outside

#axiomsClean safeCandidate15
#axiomsClean frameCandidate15

theorem values15 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_2" off=t.mem "candidate_vmul_2" off) (same1 : ∀ off, off<16384 → s.mem "vmasked_fill_2" off=t.mem "candidate_vmasked_fill_2" off)
    (j : Fin rows) :
    (runOriginal15 rest rows s).val.mem "vadd_2" j.val =
      (runCandidate15 rest rows t).val.mem "candidate_vadd_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal15,runCandidate15]
  rw [PointwiseScratch.dense_at rows "vadd_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values15

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written15 : RegionPair := ⟨"vadd_2","candidate_vadd_2",65536⟩

attribute [local irreducible] runOriginal15 runCandidate15 in
theorem pairedAt15 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_2 : 65536 ≤ limits "vmul_2") (cap_vmasked_fill_2 : 16384 ≤ limits "vmasked_fill_2") (cap_candidate_vmul_2 : 65536 ≤ limits "candidate_vmul_2") (cap_candidate_vmasked_fill_2 : 16384 ≤ limits "candidate_vmasked_fill_2") (cap_vadd_2 : 65536 ≤ limits "vadd_2") (cap_candidate_vadd_2 : 65536 ≤ limits "candidate_vadd_2") (same0 : ∀ off, off < 65536 → s.mem "vmul_2" off = t.mem "candidate_vmul_2" off) (same1 : ∀ off, off < 16384 → s.mem "vmasked_fill_2" off = t.mem "candidate_vmasked_fill_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal15 rows).surfaceBody (widthCandidate15 rows).surfaceBody
      ⟨"vadd_2","candidate_vadd_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal15 rest rows s limits cap_vmul_2 cap_vmasked_fill_2 fit (fit.trans cap_vadd_2)
  have rightSafe := safeCandidate15 rest rows t limits cap_candidate_vmul_2 cap_candidate_vmasked_fill_2 fit (fit.trans cap_candidate_vadd_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal15 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate15 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_2" i=b.mem "candidate_vadd_2" i
    rw [ha,hb]
    exact values15 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal15 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate15 rest rows t r i outside

theorem pairedStage15 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_2 : 65536 ≤ limits "vmul_2") (cap_vmasked_fill_2 : 16384 ≤ limits "vmasked_fill_2") (cap_candidate_vmul_2 : 65536 ≤ limits "candidate_vmul_2") (cap_candidate_vmasked_fill_2 : 16384 ≤ limits "candidate_vmasked_fill_2") (cap_vadd_2 : 65536 ≤ limits "vadd_2") (cap_candidate_vadd_2 : 65536 ≤ limits "candidate_vadd_2") (same0 : ∀ off, off < 65536 → s.mem "vmul_2" off = t.mem "candidate_vmul_2" off) (same1 : ∀ off, off < 16384 → s.mem "vmasked_fill_2" off = t.mem "candidate_vmasked_fill_2" off) :
    ∃ a b, StageResult (model rest) limits original15.surfaceBody candidate15.surfaceBody written15 s t a b := by
  simpa only [widthOriginal15_exact,widthCandidate15_exact,written15] using
    pairedAt15 rest limits s t 65536 (Nat.le_refl _) cap_vmul_2 cap_vmasked_fill_2 cap_candidate_vmul_2 cap_candidate_vmasked_fill_2 cap_vadd_2 cap_candidate_vadd_2 same0 same1

#axiomsClean pairedAt15

#axiomsClean pairedStage15
end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
