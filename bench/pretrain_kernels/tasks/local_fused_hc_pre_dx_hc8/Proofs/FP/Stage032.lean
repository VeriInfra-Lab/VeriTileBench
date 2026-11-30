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

def widthOriginal32 (rows : Nat) : ComputeKernel :=
  let vsum_3_ptr : RegionName := "vsum_3"
  let vmul_12_ptr : RegionName := "vmul_12"
  triton {
    r32_z = tl.arange($(rows))
    r32_value = (tl.load($(vsum_3_ptr) + ((((r32_z / $(4096)) % $(2)) * $(4096)) + (r32_z % $(4096))), dtype=tl.float32) * -0.5)
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(rows)])
    tl.store($(vmul_12_ptr) + r32_z, r32_value)
  }

theorem widthOriginal32_exact : widthOriginal32 8192=original32 := rfl

def runOriginal32 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal32 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal32 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vsum_3") (fit : rows≤8192) (out : rows≤b "vmul_12") :
    Safety.traceSafeList (model rest) b (widthOriginal32 rows).surfaceBody s := by
  simp [widthOriginal32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal32 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_12" ∨ rows ≤ i) :
    (runOriginal32 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal32]
  exact DenseRoundtrip.dense_frame rows "vmul_12" _ _ r i outside

#axiomsClean safeOriginal32
#axiomsClean frameOriginal32

def widthCandidate32 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vmul_12_ptr : RegionName := "candidate_vmul_12"
  triton {
    r32_z = tl.arange($(rows))
    r32_value = (tl.load($(candidate_vsum_3_ptr) + ((((r32_z / $(4096)) % $(2)) * $(4096)) + (r32_z % $(4096))), dtype=tl.float32) * -0.5)
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(rows)])
    tl.store($(candidate_vmul_12_ptr) + r32_z, r32_value)
  }

theorem widthCandidate32_exact : widthCandidate32 8192=candidate32 := rfl

def runCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate32 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vsum_3") (fit : rows≤8192) (out : rows≤b "candidate_vmul_12") :
    Safety.traceSafeList (model rest) b (widthCandidate32 rows).surfaceBody s := by
  simp [widthCandidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate32 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_12" ∨ rows ≤ i) :
    (runCandidate32 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate32]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_12" _ _ r i outside

#axiomsClean safeCandidate32
#axiomsClean frameCandidate32

theorem values32 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<8192 → s.mem "vsum_3" off=t.mem "candidate_vsum_3" off)
    (j : Fin rows) :
    (runOriginal32 rest rows s).val.mem "vmul_12" j.val =
      (runCandidate32 rest rows t).val.mem "candidate_vmul_12" j.val := by
  have inside := j.isLt
  simp only [runOriginal32,runCandidate32]
  rw [PointwiseScratch.dense_at rows "vmul_12" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_12" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values32

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written32 : RegionPair := ⟨"vmul_12","candidate_vmul_12",8192⟩

attribute [local irreducible] runOriginal32 runCandidate32 in
theorem pairedAt32 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vsum_3 : 8192 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 8192 ≤ limits "candidate_vsum_3") (cap_vmul_12 : 8192 ≤ limits "vmul_12") (cap_candidate_vmul_12 : 8192 ≤ limits "candidate_vmul_12") (same0 : ∀ off, off < 8192 → s.mem "vsum_3" off = t.mem "candidate_vsum_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal32 rows).surfaceBody (widthCandidate32 rows).surfaceBody
      ⟨"vmul_12","candidate_vmul_12",rows⟩ s t a b := by
  have leftSafe := safeOriginal32 rest rows s limits cap_vsum_3 fit (fit.trans cap_vmul_12)
  have rightSafe := safeCandidate32 rest rows t limits cap_candidate_vsum_3 fit (fit.trans cap_candidate_vmul_12)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal32 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate32 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_12" i=b.mem "candidate_vmul_12" i
    rw [ha,hb]
    exact values32 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal32 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate32 rest rows t r i outside

theorem pairedStage32 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_3 : 8192 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 8192 ≤ limits "candidate_vsum_3") (cap_vmul_12 : 8192 ≤ limits "vmul_12") (cap_candidate_vmul_12 : 8192 ≤ limits "candidate_vmul_12") (same0 : ∀ off, off < 8192 → s.mem "vsum_3" off = t.mem "candidate_vsum_3" off) :
    ∃ a b, StageResult (model rest) limits original32.surfaceBody candidate32.surfaceBody written32 s t a b := by
  simpa only [widthOriginal32_exact,widthCandidate32_exact,written32] using
    pairedAt32 rest limits s t 8192 (Nat.le_refl _) cap_vsum_3 cap_candidate_vsum_3 cap_vmul_12 cap_candidate_vmul_12 same0

#axiomsClean pairedAt32

#axiomsClean pairedStage32
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
