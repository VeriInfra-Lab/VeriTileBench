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

def widthOriginal142 (rows : Nat) : ComputeKernel :=
  let vadd_18_ptr : RegionName := "vadd_18"
  let vto_copy_33_ptr : RegionName := "vto_copy_33"
  triton {
    r142_z = tl.arange($(rows))
    r142_value = tl.load($(vadd_18_ptr) + ((((r142_z / $(32768)) % $(2)) * $(32768)) + (((r142_z / $(256)) % $(128)) * $(256)) + (r142_z % $(256))), dtype=tl.float32)
    r142_value = r142_value.to(tl.bfloat16)
    r142_value = tl.broadcast_to(r142_value, [$(rows)])
    tl.store($(vto_copy_33_ptr) + r142_z, r142_value)
  }

theorem widthOriginal142_exact : widthOriginal142 65536=original142 := rfl

def runOriginal142 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal142 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal142,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal142 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vadd_18") (fit : rows≤65536) (out : rows≤b "vto_copy_33") :
    Safety.traceSafeList (model rest) b (widthOriginal142 rows).surfaceBody s := by
  simp [widthOriginal142,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal142 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_33" ∨ rows ≤ i) :
    (runOriginal142 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal142]
  exact DenseRoundtrip.dense_frame rows "vto_copy_33" _ _ r i outside

#axiomsClean safeOriginal142
#axiomsClean frameOriginal142

def widthCandidate142 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_18_ptr : RegionName := "candidate_vadd_18"
  let candidate_vto_copy_33_ptr : RegionName := "candidate_vto_copy_33"
  triton {
    r142_z = tl.arange($(rows))
    r142_value = tl.load($(candidate_vadd_18_ptr) + ((((r142_z / $(32768)) % $(2)) * $(32768)) + (((r142_z / $(256)) % $(128)) * $(256)) + (r142_z % $(256))), dtype=tl.float32)
    r142_value = r142_value.to(tl.bfloat16)
    r142_value = tl.broadcast_to(r142_value, [$(rows)])
    tl.store($(candidate_vto_copy_33_ptr) + r142_z, r142_value)
  }

theorem widthCandidate142_exact : widthCandidate142 65536=candidate142 := rfl

def runCandidate142 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate142 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate142,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate142 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vadd_18") (fit : rows≤65536) (out : rows≤b "candidate_vto_copy_33") :
    Safety.traceSafeList (model rest) b (widthCandidate142 rows).surfaceBody s := by
  simp [widthCandidate142,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate142 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_33" ∨ rows ≤ i) :
    (runCandidate142 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate142]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_33" _ _ r i outside

#axiomsClean safeCandidate142
#axiomsClean frameCandidate142

theorem values142 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vadd_18" off=t.mem "candidate_vadd_18" off)
    (j : Fin rows) :
    (runOriginal142 rest rows s).val.mem "vto_copy_33" j.val =
      (runCandidate142 rest rows t).val.mem "candidate_vto_copy_33" j.val := by
  have inside := j.isLt
  simp only [runOriginal142,runCandidate142]
  rw [PointwiseScratch.dense_at rows "vto_copy_33" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_33" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values142

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written142 : RegionPair := ⟨"vto_copy_33","candidate_vto_copy_33",65536⟩

attribute [local irreducible] runOriginal142 runCandidate142 in
theorem pairedAt142 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vadd_18 : 65536 ≤ limits "vadd_18") (cap_candidate_vadd_18 : 65536 ≤ limits "candidate_vadd_18") (cap_vto_copy_33 : 65536 ≤ limits "vto_copy_33") (cap_candidate_vto_copy_33 : 65536 ≤ limits "candidate_vto_copy_33") (same0 : ∀ off, off < 65536 → s.mem "vadd_18" off = t.mem "candidate_vadd_18" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal142 rows).surfaceBody (widthCandidate142 rows).surfaceBody
      ⟨"vto_copy_33","candidate_vto_copy_33",rows⟩ s t a b := by
  have leftSafe := safeOriginal142 rest rows s limits cap_vadd_18 fit (fit.trans cap_vto_copy_33)
  have rightSafe := safeCandidate142 rest rows t limits cap_candidate_vadd_18 fit (fit.trans cap_candidate_vto_copy_33)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal142 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate142 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_33" i=b.mem "candidate_vto_copy_33" i
    rw [ha,hb]
    exact values142 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal142 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate142 rest rows t r i outside

theorem pairedStage142 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_18 : 65536 ≤ limits "vadd_18") (cap_candidate_vadd_18 : 65536 ≤ limits "candidate_vadd_18") (cap_vto_copy_33 : 65536 ≤ limits "vto_copy_33") (cap_candidate_vto_copy_33 : 65536 ≤ limits "candidate_vto_copy_33") (same0 : ∀ off, off < 65536 → s.mem "vadd_18" off = t.mem "candidate_vadd_18" off) :
    ∃ a b, StageResult (model rest) limits original142.surfaceBody candidate142.surfaceBody written142 s t a b := by
  simpa only [widthOriginal142_exact,widthCandidate142_exact,written142] using
    pairedAt142 rest limits s t 65536 (Nat.le_refl _) cap_vadd_18 cap_candidate_vadd_18 cap_vto_copy_33 cap_candidate_vto_copy_33 same0

#axiomsClean pairedAt142

#axiomsClean pairedStage142
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
