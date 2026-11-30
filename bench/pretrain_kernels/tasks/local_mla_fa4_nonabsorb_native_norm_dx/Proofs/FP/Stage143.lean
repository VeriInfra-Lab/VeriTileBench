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

def widthOriginal143 (rows : Nat) : ComputeKernel :=
  let vadd_16_ptr : RegionName := "vadd_16"
  let vto_copy_33_ptr : RegionName := "vto_copy_33"
  let vcat_6_ptr : RegionName := "vcat_6"
  triton {
    r143_z = tl.arange($(rows))
    r143_value = tl.where((r143_z % $(320)) < $(256), tl.load($(vto_copy_33_ptr) + ((((r143_z / $(40960)) % $(2)) * $(32768)) + (((r143_z / $(320)) % $(128)) * $(256)) + (((r143_z % $(320)) - $(0)) % $(256))), dtype=tl.bfloat16), tl.load($(vadd_16_ptr) + ((((((((r143_z / $(40960)) % $(2)) * $(8192)) + (((r143_z / $(320)) % $(128)) * $(64)) + ((r143_z % $(320)) - $(256))) / $(8192)) % $(2)) * $(8192)) + (((((((r143_z / $(40960)) % $(2)) * $(8192)) + (((r143_z / $(320)) % $(128)) * $(64)) + ((r143_z % $(320)) - $(256))) / $(64)) % $(128)) * $(64)) + (((((r143_z / $(40960)) % $(2)) * $(8192)) + (((r143_z / $(320)) % $(128)) * $(64)) + ((r143_z % $(320)) - $(256))) % $(64))), dtype=tl.bfloat16))
    r143_value = r143_value.to(tl.bfloat16)
    r143_value = tl.broadcast_to(r143_value, [$(rows)])
    tl.store($(vcat_6_ptr) + r143_z, r143_value)
  }

theorem widthOriginal143_exact : widthOriginal143 81920=original143 := rfl

def runOriginal143 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal143 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal143,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal143 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vto_copy_33") (lower1 : 16384≤b "vadd_16") (fit : rows≤81920) (out : rows≤b "vcat_6") :
    Safety.traceSafeList (model rest) b (widthOriginal143 rows).surfaceBody s := by
  simp [widthOriginal143,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal143 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_6" ∨ rows ≤ i) :
    (runOriginal143 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal143]
  exact DenseRoundtrip.dense_frame rows "vcat_6" _ _ r i outside

#axiomsClean safeOriginal143
#axiomsClean frameOriginal143

def widthCandidate143 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_16_ptr : RegionName := "candidate_vadd_16"
  let candidate_vto_copy_33_ptr : RegionName := "candidate_vto_copy_33"
  let candidate_vcat_6_ptr : RegionName := "candidate_vcat_6"
  triton {
    r143_z = tl.arange($(rows))
    r143_value = tl.where((r143_z % $(320)) < $(256), tl.load($(candidate_vto_copy_33_ptr) + ((((r143_z / $(40960)) % $(2)) * $(32768)) + (((r143_z / $(320)) % $(128)) * $(256)) + (((r143_z % $(320)) - $(0)) % $(256))), dtype=tl.bfloat16), tl.load($(candidate_vadd_16_ptr) + ((((((((r143_z / $(40960)) % $(2)) * $(8192)) + (((r143_z / $(320)) % $(128)) * $(64)) + ((r143_z % $(320)) - $(256))) / $(8192)) % $(2)) * $(8192)) + (((((((r143_z / $(40960)) % $(2)) * $(8192)) + (((r143_z / $(320)) % $(128)) * $(64)) + ((r143_z % $(320)) - $(256))) / $(64)) % $(128)) * $(64)) + (((((r143_z / $(40960)) % $(2)) * $(8192)) + (((r143_z / $(320)) % $(128)) * $(64)) + ((r143_z % $(320)) - $(256))) % $(64))), dtype=tl.bfloat16))
    r143_value = r143_value.to(tl.bfloat16)
    r143_value = tl.broadcast_to(r143_value, [$(rows)])
    tl.store($(candidate_vcat_6_ptr) + r143_z, r143_value)
  }

theorem widthCandidate143_exact : widthCandidate143 81920=candidate143 := rfl

def runCandidate143 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate143 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate143,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate143 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vto_copy_33") (lower1 : 16384≤b "candidate_vadd_16") (fit : rows≤81920) (out : rows≤b "candidate_vcat_6") :
    Safety.traceSafeList (model rest) b (widthCandidate143 rows).surfaceBody s := by
  simp [widthCandidate143,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate143 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_6" ∨ rows ≤ i) :
    (runCandidate143 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate143]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_6" _ _ r i outside

#axiomsClean safeCandidate143
#axiomsClean frameCandidate143

theorem values143 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤81920)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_33" off=t.mem "candidate_vto_copy_33" off) (same1 : ∀ off, off<16384 → s.mem "vadd_16" off=t.mem "candidate_vadd_16" off)
    (j : Fin rows) :
    (runOriginal143 rest rows s).val.mem "vcat_6" j.val =
      (runCandidate143 rest rows t).val.mem "candidate_vcat_6" j.val := by
  have inside := j.isLt
  simp only [runOriginal143,runCandidate143]
  rw [PointwiseScratch.dense_at rows "vcat_6" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vcat_6" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values143

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written143 : RegionPair := ⟨"vcat_6","candidate_vcat_6",81920⟩

attribute [local irreducible] runOriginal143 runCandidate143 in
theorem pairedAt143 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 81920) (cap_vto_copy_33 : 65536 ≤ limits "vto_copy_33") (cap_vadd_16 : 16384 ≤ limits "vadd_16") (cap_candidate_vto_copy_33 : 65536 ≤ limits "candidate_vto_copy_33") (cap_candidate_vadd_16 : 16384 ≤ limits "candidate_vadd_16") (cap_vcat_6 : 81920 ≤ limits "vcat_6") (cap_candidate_vcat_6 : 81920 ≤ limits "candidate_vcat_6") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_33" off = t.mem "candidate_vto_copy_33" off) (same1 : ∀ off, off < 16384 → s.mem "vadd_16" off = t.mem "candidate_vadd_16" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal143 rows).surfaceBody (widthCandidate143 rows).surfaceBody
      ⟨"vcat_6","candidate_vcat_6",rows⟩ s t a b := by
  have leftSafe := safeOriginal143 rest rows s limits cap_vto_copy_33 cap_vadd_16 fit (fit.trans cap_vcat_6)
  have rightSafe := safeCandidate143 rest rows t limits cap_candidate_vto_copy_33 cap_candidate_vadd_16 fit (fit.trans cap_candidate_vcat_6)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal143 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate143 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vcat_6" i=b.mem "candidate_vcat_6" i
    rw [ha,hb]
    exact values143 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal143 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate143 rest rows t r i outside

theorem pairedStage143 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_33 : 65536 ≤ limits "vto_copy_33") (cap_vadd_16 : 16384 ≤ limits "vadd_16") (cap_candidate_vto_copy_33 : 65536 ≤ limits "candidate_vto_copy_33") (cap_candidate_vadd_16 : 16384 ≤ limits "candidate_vadd_16") (cap_vcat_6 : 81920 ≤ limits "vcat_6") (cap_candidate_vcat_6 : 81920 ≤ limits "candidate_vcat_6") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_33" off = t.mem "candidate_vto_copy_33" off) (same1 : ∀ off, off < 16384 → s.mem "vadd_16" off = t.mem "candidate_vadd_16" off) :
    ∃ a b, StageResult (model rest) limits original143.surfaceBody candidate143.surfaceBody written143 s t a b := by
  simpa only [widthOriginal143_exact,widthCandidate143_exact,written143] using
    pairedAt143 rest limits s t 81920 (Nat.le_refl _) cap_vto_copy_33 cap_vadd_16 cap_candidate_vto_copy_33 cap_candidate_vadd_16 cap_vcat_6 cap_candidate_vcat_6 same0 same1

#axiomsClean pairedAt143

#axiomsClean pairedStage143
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
