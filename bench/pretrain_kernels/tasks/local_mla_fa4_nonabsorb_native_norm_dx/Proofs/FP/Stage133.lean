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

def widthOriginal133 (rows : Nat) : ComputeKernel :=
  let vmul_32_ptr : RegionName := "vmul_32"
  let vsum_2_ptr : RegionName := "vsum_2"
  triton {
    r133_z = tl.arange($(rows))
    r133_lane = tl.arange($(256))
    r133_value = tl.sum(tl.load($(vmul_32_ptr) + ((((r133_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r133_z[:, None] % $(128)) * $(256)) + r133_lane[None, :]), dtype=tl.float32), axis=1)
    r133_value = r133_value.to(tl.float32)
    r133_value = tl.broadcast_to(r133_value, [$(rows)])
    tl.store($(vsum_2_ptr) + r133_z, r133_value)
  }

theorem widthOriginal133_exact : widthOriginal133 256=original133 := rfl

def runOriginal133 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal133 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal133,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal133 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_32") (fit : rows≤256) (out : rows≤b "vsum_2") :
    Safety.traceSafeList (model rest) b (widthOriginal133 rows).surfaceBody s := by
  simp [widthOriginal133,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal133 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsum_2" ∨ rows ≤ i) :
    (runOriginal133 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal133]
  exact DenseRoundtrip.dense_frame rows "vsum_2" _ _ r i outside

#axiomsClean safeOriginal133
#axiomsClean frameOriginal133

def widthCandidate133 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_32_ptr : RegionName := "candidate_vmul_32"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  triton {
    r133_z = tl.arange($(rows))
    r133_lane = tl.arange($(256))
    r133_value = tl.sum(tl.load($(candidate_vmul_32_ptr) + ((((r133_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r133_z[:, None] % $(128)) * $(256)) + r133_lane[None, :]), dtype=tl.float32), axis=1)
    r133_value = r133_value.to(tl.float32)
    r133_value = tl.broadcast_to(r133_value, [$(rows)])
    tl.store($(candidate_vsum_2_ptr) + r133_z, r133_value)
  }

theorem widthCandidate133_exact : widthCandidate133 256=candidate133 := rfl

def runCandidate133 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate133 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate133,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate133 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_32") (fit : rows≤256) (out : rows≤b "candidate_vsum_2") :
    Safety.traceSafeList (model rest) b (widthCandidate133 rows).surfaceBody s := by
  simp [widthCandidate133,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate133 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_2" ∨ rows ≤ i) :
    (runCandidate133 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate133]
  exact DenseRoundtrip.dense_frame rows "candidate_vsum_2" _ _ r i outside

#axiomsClean safeCandidate133
#axiomsClean frameCandidate133

theorem values133 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<65536 → s.mem "vmul_32" off=t.mem "candidate_vmul_32" off)
    (j : Fin rows) :
    (runOriginal133 rest rows s).val.mem "vsum_2" j.val =
      (runCandidate133 rest rows t).val.mem "candidate_vsum_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal133,runCandidate133]
  rw [PointwiseScratch.dense_at rows "vsum_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsum_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values133

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written133 : RegionPair := ⟨"vsum_2","candidate_vsum_2",256⟩

attribute [local irreducible] runOriginal133 runCandidate133 in
theorem pairedAt133 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vmul_32 : 65536 ≤ limits "vmul_32") (cap_candidate_vmul_32 : 65536 ≤ limits "candidate_vmul_32") (cap_vsum_2 : 256 ≤ limits "vsum_2") (cap_candidate_vsum_2 : 256 ≤ limits "candidate_vsum_2") (same0 : ∀ off, off < 65536 → s.mem "vmul_32" off = t.mem "candidate_vmul_32" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal133 rows).surfaceBody (widthCandidate133 rows).surfaceBody
      ⟨"vsum_2","candidate_vsum_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal133 rest rows s limits cap_vmul_32 fit (fit.trans cap_vsum_2)
  have rightSafe := safeCandidate133 rest rows t limits cap_candidate_vmul_32 fit (fit.trans cap_candidate_vsum_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal133 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate133 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsum_2" i=b.mem "candidate_vsum_2" i
    rw [ha,hb]
    exact values133 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal133 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate133 rest rows t r i outside

theorem pairedStage133 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_32 : 65536 ≤ limits "vmul_32") (cap_candidate_vmul_32 : 65536 ≤ limits "candidate_vmul_32") (cap_vsum_2 : 256 ≤ limits "vsum_2") (cap_candidate_vsum_2 : 256 ≤ limits "candidate_vsum_2") (same0 : ∀ off, off < 65536 → s.mem "vmul_32" off = t.mem "candidate_vmul_32" off) :
    ∃ a b, StageResult (model rest) limits original133.surfaceBody candidate133.surfaceBody written133 s t a b := by
  simpa only [widthOriginal133_exact,widthCandidate133_exact,written133] using
    pairedAt133 rest limits s t 256 (Nat.le_refl _) cap_vmul_32 cap_candidate_vmul_32 cap_vsum_2 cap_candidate_vsum_2 same0

#axiomsClean pairedAt133

#axiomsClean pairedStage133
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
