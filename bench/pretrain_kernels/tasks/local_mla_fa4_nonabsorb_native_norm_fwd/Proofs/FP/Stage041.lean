import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal41 (rows : Nat) : ComputeKernel :=
  let vsub_ptr : RegionName := "vsub"
  let vadd_4_ptr : RegionName := "vadd_4"
  let vcat_ptr : RegionName := "vcat"
  triton {
    r41_z = tl.arange($(rows))
    r41_value = tl.where((r41_z % $(64)) < $(32), tl.load($(vsub_ptr) + ((((r41_z / $(65536)) % $(2)) * $(32768)) + (((r41_z / $(8192)) % $(8)) * $(4096)) + (((r41_z / $(64)) % $(128)) * $(32)) + (((r41_z % $(64)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(vadd_4_ptr) + ((((r41_z / $(65536)) % $(2)) * $(32768)) + (((r41_z / $(8192)) % $(8)) * $(4096)) + (((r41_z / $(64)) % $(128)) * $(32)) + (((r41_z % $(64)) - $(32)) % $(32))), dtype=tl.bfloat16))
    r41_value = r41_value.to(tl.bfloat16)
    r41_value = tl.broadcast_to(r41_value, [$(rows)])
    tl.store($(vcat_ptr) + r41_z, r41_value)
  }

theorem widthOriginal41_exact : widthOriginal41 131072=original41 := rfl

def runOriginal41 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal41 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal41 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vsub") (lower1 : 65536≤b "vadd_4") (fit : rows≤131072) (out : rows≤b "vcat") :
    Safety.traceSafeList (model rest) b (widthOriginal41 rows).surfaceBody s := by
  simp [widthOriginal41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal41 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat" ∨ rows ≤ i) :
    (runOriginal41 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal41]
  exact DenseRoundtrip.dense_frame rows "vcat" _ _ r i outside

#axiomsClean safeOriginal41
#axiomsClean frameOriginal41

def widthCandidate41 (rows : Nat) : ComputeKernel :=
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vadd_4_ptr : RegionName := "candidate_vadd_4"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  triton {
    r41_z = tl.arange($(rows))
    r41_value = tl.where((r41_z % $(64)) < $(32), tl.load($(candidate_vsub_ptr) + ((((r41_z / $(65536)) % $(2)) * $(32768)) + (((r41_z / $(8192)) % $(8)) * $(4096)) + (((r41_z / $(64)) % $(128)) * $(32)) + (((r41_z % $(64)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(candidate_vadd_4_ptr) + ((((r41_z / $(65536)) % $(2)) * $(32768)) + (((r41_z / $(8192)) % $(8)) * $(4096)) + (((r41_z / $(64)) % $(128)) * $(32)) + (((r41_z % $(64)) - $(32)) % $(32))), dtype=tl.bfloat16))
    r41_value = r41_value.to(tl.bfloat16)
    r41_value = tl.broadcast_to(r41_value, [$(rows)])
    tl.store($(candidate_vcat_ptr) + r41_z, r41_value)
  }

theorem widthCandidate41_exact : widthCandidate41 131072=candidate41 := rfl

def runCandidate41 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate41 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate41 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vsub") (lower1 : 65536≤b "candidate_vadd_4") (fit : rows≤131072) (out : rows≤b "candidate_vcat") :
    Safety.traceSafeList (model rest) b (widthCandidate41 rows).surfaceBody s := by
  simp [widthCandidate41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate41 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat" ∨ rows ≤ i) :
    (runCandidate41 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate41]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat" _ _ r i outside

#axiomsClean safeCandidate41
#axiomsClean frameCandidate41

theorem values41 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<65536 → s.mem "vsub" off=t.mem "candidate_vsub" off) (same1 : ∀ off, off<65536 → s.mem "vadd_4" off=t.mem "candidate_vadd_4" off)
    (j : Fin rows) :
    (runOriginal41 rest rows s).val.mem "vcat" j.val =
      (runCandidate41 rest rows t).val.mem "candidate_vcat" j.val := by
  have inside := j.isLt
  simp only [runOriginal41,runCandidate41]
  rw [PointwiseScratch.dense_at rows "vcat" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vcat" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values41

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written41 : RegionPair := ⟨"vcat","candidate_vcat",131072⟩

attribute [local irreducible] runOriginal41 runCandidate41 in
theorem pairedAt41 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vsub : 65536 ≤ limits "vsub") (cap_vadd_4 : 65536 ≤ limits "vadd_4") (cap_candidate_vsub : 65536 ≤ limits "candidate_vsub") (cap_candidate_vadd_4 : 65536 ≤ limits "candidate_vadd_4") (cap_vcat : 131072 ≤ limits "vcat") (cap_candidate_vcat : 131072 ≤ limits "candidate_vcat") (same0 : ∀ off, off < 65536 → s.mem "vsub" off = t.mem "candidate_vsub" off) (same1 : ∀ off, off < 65536 → s.mem "vadd_4" off = t.mem "candidate_vadd_4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal41 rows).surfaceBody (widthCandidate41 rows).surfaceBody
      ⟨"vcat","candidate_vcat",rows⟩ s t a b := by
  have leftSafe := safeOriginal41 rest rows s limits cap_vsub cap_vadd_4 fit (fit.trans cap_vcat)
  have rightSafe := safeCandidate41 rest rows t limits cap_candidate_vsub cap_candidate_vadd_4 fit (fit.trans cap_candidate_vcat)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal41 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate41 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vcat" i=b.mem "candidate_vcat" i
    rw [ha,hb]
    exact values41 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal41 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate41 rest rows t r i outside

theorem pairedStage41 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsub : 65536 ≤ limits "vsub") (cap_vadd_4 : 65536 ≤ limits "vadd_4") (cap_candidate_vsub : 65536 ≤ limits "candidate_vsub") (cap_candidate_vadd_4 : 65536 ≤ limits "candidate_vadd_4") (cap_vcat : 131072 ≤ limits "vcat") (cap_candidate_vcat : 131072 ≤ limits "candidate_vcat") (same0 : ∀ off, off < 65536 → s.mem "vsub" off = t.mem "candidate_vsub" off) (same1 : ∀ off, off < 65536 → s.mem "vadd_4" off = t.mem "candidate_vadd_4" off) :
    ∃ a b, StageResult (model rest) limits original41.surfaceBody candidate41.surfaceBody written41 s t a b := by
  simpa only [widthOriginal41_exact,widthCandidate41_exact,written41] using
    pairedAt41 rest limits s t 131072 (Nat.le_refl _) cap_vsub cap_vadd_4 cap_candidate_vsub cap_candidate_vadd_4 cap_vcat cap_candidate_vcat same0 same1

#axiomsClean pairedAt41

#axiomsClean pairedStage41
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
