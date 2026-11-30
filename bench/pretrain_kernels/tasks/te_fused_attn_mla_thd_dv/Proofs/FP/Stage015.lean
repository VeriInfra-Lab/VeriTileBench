import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dv.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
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
  let vmasked_fill_ptr : RegionName := "vmasked_fill"
  let vmul_ptr : RegionName := "vmul"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = (tl.load($(vmul_ptr) + ((((r15_z / $(16384)) % $(4)) * $(16384)) + (((r15_z / $(128)) % $(128)) * $(128)) + (r15_z % $(128))), dtype=tl.bfloat16) + tl.load($(vmasked_fill_ptr) + ((((r15_z / $(128)) % $(128)) * $(128)) + (r15_z % $(128))), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(vadd_ptr) + r15_z, r15_value)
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
    (lower0 : 65536≤b "vmul") (lower1 : 16384≤b "vmasked_fill") (fit : rows≤65536) (out : rows≤b "vadd") :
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
    (r : RegionName) (i : Nat) (outside : r≠"vadd" ∨ rows ≤ i) :
    (runOriginal15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal15]
  exact DenseRoundtrip.dense_frame rows "vadd" _ _ r i outside

#axiomsClean safeOriginal15
#axiomsClean frameOriginal15

def widthCandidate15 (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_ptr : RegionName := "candidate_vmasked_fill"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r15_z = tl.arange($(rows))
    r15_value = (tl.load($(candidate_vmul_ptr) + ((((r15_z / $(16384)) % $(4)) * $(16384)) + (((r15_z / $(128)) % $(128)) * $(128)) + (r15_z % $(128))), dtype=tl.bfloat16) + tl.load($(candidate_vmasked_fill_ptr) + ((((r15_z / $(128)) % $(128)) * $(128)) + (r15_z % $(128))), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(rows)])
    tl.store($(candidate_vadd_ptr) + r15_z, r15_value)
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
    (lower0 : 65536≤b "candidate_vmul") (lower1 : 16384≤b "candidate_vmasked_fill") (fit : rows≤65536) (out : rows≤b "candidate_vadd") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd" ∨ rows ≤ i) :
    (runCandidate15 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate15]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd" _ _ r i outside

#axiomsClean safeCandidate15
#axiomsClean frameCandidate15

theorem values15 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul" off=t.mem "candidate_vmul" off) (same1 : ∀ off, off<16384 → s.mem "vmasked_fill" off=t.mem "candidate_vmasked_fill" off)
    (j : Fin rows) :
    (runOriginal15 rest rows s).val.mem "vadd" j.val =
      (runCandidate15 rest rows t).val.mem "candidate_vadd" j.val := by
  have inside := j.isLt
  simp only [runOriginal15,runCandidate15]
  rw [PointwiseScratch.dense_at rows "vadd" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values15

end
end VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written15 : RegionPair := ⟨"vadd","candidate_vadd",65536⟩

attribute [local irreducible] runOriginal15 runCandidate15 in
theorem pairedAt15 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul : 65536 ≤ limits "vmul") (cap_vmasked_fill : 16384 ≤ limits "vmasked_fill") (cap_candidate_vmul : 65536 ≤ limits "candidate_vmul") (cap_candidate_vmasked_fill : 16384 ≤ limits "candidate_vmasked_fill") (cap_vadd : 65536 ≤ limits "vadd") (cap_candidate_vadd : 65536 ≤ limits "candidate_vadd") (same0 : ∀ off, off < 65536 → s.mem "vmul" off = t.mem "candidate_vmul" off) (same1 : ∀ off, off < 16384 → s.mem "vmasked_fill" off = t.mem "candidate_vmasked_fill" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal15 rows).surfaceBody (widthCandidate15 rows).surfaceBody
      ⟨"vadd","candidate_vadd",rows⟩ s t a b := by
  have leftSafe := safeOriginal15 rest rows s limits cap_vmul cap_vmasked_fill fit (fit.trans cap_vadd)
  have rightSafe := safeCandidate15 rest rows t limits cap_candidate_vmul cap_candidate_vmasked_fill fit (fit.trans cap_candidate_vadd)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal15 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate15 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd" i=b.mem "candidate_vadd" i
    rw [ha,hb]
    exact values15 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal15 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate15 rest rows t r i outside

theorem pairedStage15 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul : 65536 ≤ limits "vmul") (cap_vmasked_fill : 16384 ≤ limits "vmasked_fill") (cap_candidate_vmul : 65536 ≤ limits "candidate_vmul") (cap_candidate_vmasked_fill : 16384 ≤ limits "candidate_vmasked_fill") (cap_vadd : 65536 ≤ limits "vadd") (cap_candidate_vadd : 65536 ≤ limits "candidate_vadd") (same0 : ∀ off, off < 65536 → s.mem "vmul" off = t.mem "candidate_vmul" off) (same1 : ∀ off, off < 16384 → s.mem "vmasked_fill" off = t.mem "candidate_vmasked_fill" off) :
    ∃ a b, StageResult (model rest) limits original15.surfaceBody candidate15.surfaceBody written15 s t a b := by
  simpa only [widthOriginal15_exact,widthCandidate15_exact,written15] using
    pairedAt15 rest limits s t 65536 (Nat.le_refl _) cap_vmul cap_vmasked_fill cap_candidate_vmul cap_candidate_vmasked_fill cap_vadd cap_candidate_vadd same0 same1

#axiomsClean pairedAt15

#axiomsClean pairedStage15
end
end VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient
