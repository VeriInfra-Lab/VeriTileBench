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

def widthOriginal159 (rows : Nat) : ComputeKernel :=
  let vadd_19_ptr : RegionName := "vadd_19"
  let vto_copy_35_ptr : RegionName := "vto_copy_35"
  triton {
    r159_z = tl.arange($(rows))
    r159_value = tl.load($(vadd_19_ptr) + ((((r159_z / $(32768)) % $(2)) * $(32768)) + (((r159_z / $(256)) % $(128)) * $(256)) + (r159_z % $(256))), dtype=tl.float32)
    r159_value = r159_value.to(tl.bfloat16)
    r159_value = tl.broadcast_to(r159_value, [$(rows)])
    tl.store($(vto_copy_35_ptr) + r159_z, r159_value)
  }

theorem widthOriginal159_exact : widthOriginal159 65536=original159 := rfl

def runOriginal159 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal159 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal159,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal159 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vadd_19") (fit : rows≤65536) (out : rows≤b "vto_copy_35") :
    Safety.traceSafeList (model rest) b (widthOriginal159 rows).surfaceBody s := by
  simp [widthOriginal159,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal159 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_35" ∨ rows ≤ i) :
    (runOriginal159 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal159]
  exact DenseRoundtrip.dense_frame rows "vto_copy_35" _ _ r i outside

#axiomsClean safeOriginal159
#axiomsClean frameOriginal159

def widthCandidate159 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_19_ptr : RegionName := "candidate_vadd_19"
  let candidate_vto_copy_35_ptr : RegionName := "candidate_vto_copy_35"
  triton {
    r159_z = tl.arange($(rows))
    r159_value = tl.load($(candidate_vadd_19_ptr) + ((((r159_z / $(32768)) % $(2)) * $(32768)) + (((r159_z / $(256)) % $(128)) * $(256)) + (r159_z % $(256))), dtype=tl.float32)
    r159_value = r159_value.to(tl.bfloat16)
    r159_value = tl.broadcast_to(r159_value, [$(rows)])
    tl.store($(candidate_vto_copy_35_ptr) + r159_z, r159_value)
  }

theorem widthCandidate159_exact : widthCandidate159 65536=candidate159 := rfl

def runCandidate159 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate159 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate159,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate159 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vadd_19") (fit : rows≤65536) (out : rows≤b "candidate_vto_copy_35") :
    Safety.traceSafeList (model rest) b (widthCandidate159 rows).surfaceBody s := by
  simp [widthCandidate159,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate159 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_35" ∨ rows ≤ i) :
    (runCandidate159 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate159]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_35" _ _ r i outside

#axiomsClean safeCandidate159
#axiomsClean frameCandidate159

theorem values159 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vadd_19" off=t.mem "candidate_vadd_19" off)
    (j : Fin rows) :
    (runOriginal159 rest rows s).val.mem "vto_copy_35" j.val =
      (runCandidate159 rest rows t).val.mem "candidate_vto_copy_35" j.val := by
  have inside := j.isLt
  simp only [runOriginal159,runCandidate159]
  rw [PointwiseScratch.dense_at rows "vto_copy_35" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_35" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values159

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written159 : RegionPair := ⟨"vto_copy_35","candidate_vto_copy_35",65536⟩

attribute [local irreducible] runOriginal159 runCandidate159 in
theorem pairedAt159 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vadd_19 : 65536 ≤ limits "vadd_19") (cap_candidate_vadd_19 : 65536 ≤ limits "candidate_vadd_19") (cap_vto_copy_35 : 65536 ≤ limits "vto_copy_35") (cap_candidate_vto_copy_35 : 65536 ≤ limits "candidate_vto_copy_35") (same0 : ∀ off, off < 65536 → s.mem "vadd_19" off = t.mem "candidate_vadd_19" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal159 rows).surfaceBody (widthCandidate159 rows).surfaceBody
      ⟨"vto_copy_35","candidate_vto_copy_35",rows⟩ s t a b := by
  have leftSafe := safeOriginal159 rest rows s limits cap_vadd_19 fit (fit.trans cap_vto_copy_35)
  have rightSafe := safeCandidate159 rest rows t limits cap_candidate_vadd_19 fit (fit.trans cap_candidate_vto_copy_35)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal159 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate159 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_35" i=b.mem "candidate_vto_copy_35" i
    rw [ha,hb]
    exact values159 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal159 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate159 rest rows t r i outside

theorem pairedStage159 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_19 : 65536 ≤ limits "vadd_19") (cap_candidate_vadd_19 : 65536 ≤ limits "candidate_vadd_19") (cap_vto_copy_35 : 65536 ≤ limits "vto_copy_35") (cap_candidate_vto_copy_35 : 65536 ≤ limits "candidate_vto_copy_35") (same0 : ∀ off, off < 65536 → s.mem "vadd_19" off = t.mem "candidate_vadd_19" off) :
    ∃ a b, StageResult (model rest) limits original159.surfaceBody candidate159.surfaceBody written159 s t a b := by
  simpa only [widthOriginal159_exact,widthCandidate159_exact,written159] using
    pairedAt159 rest limits s t 65536 (Nat.le_refl _) cap_vadd_19 cap_candidate_vadd_19 cap_vto_copy_35 cap_candidate_vto_copy_35 same0

#axiomsClean pairedAt159

#axiomsClean pairedStage159
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
