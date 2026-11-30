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

def widthOriginal67 (rows : Nat) : ComputeKernel :=
  let vbmm_4_ptr : RegionName := "vbmm_4"
  let vmul_20_ptr : RegionName := "vmul_20"
  triton {
    r67_z = tl.arange($(rows))
    r67_value = (tl.load($(vbmm_4_ptr) + ((((r67_z / $(16384)) % $(8)) * $(16384)) + (((r67_z / $(128)) % $(128)) * $(128)) + (r67_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
    r67_value = r67_value.to(tl.float32)
    r67_value = tl.broadcast_to(r67_value, [$(rows)])
    tl.store($(vmul_20_ptr) + r67_z, r67_value)
  }

theorem widthOriginal67_exact : widthOriginal67 131072=original67 := rfl

def runOriginal67 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal67 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal67,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal67 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vbmm_4") (fit : rows≤131072) (out : rows≤b "vmul_20") :
    Safety.traceSafeList (model rest) b (widthOriginal67 rows).surfaceBody s := by
  simp [widthOriginal67,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal67 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_20" ∨ rows ≤ i) :
    (runOriginal67 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal67]
  exact DenseRoundtrip.dense_frame rows "vmul_20" _ _ r i outside

#axiomsClean safeOriginal67
#axiomsClean frameOriginal67

def widthCandidate67 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_4_ptr : RegionName := "candidate_vbmm_4"
  let candidate_vmul_20_ptr : RegionName := "candidate_vmul_20"
  triton {
    r67_z = tl.arange($(rows))
    r67_value = (tl.load($(candidate_vbmm_4_ptr) + ((((r67_z / $(16384)) % $(8)) * $(16384)) + (((r67_z / $(128)) % $(128)) * $(128)) + (r67_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
    r67_value = r67_value.to(tl.float32)
    r67_value = tl.broadcast_to(r67_value, [$(rows)])
    tl.store($(candidate_vmul_20_ptr) + r67_z, r67_value)
  }

theorem widthCandidate67_exact : widthCandidate67 131072=candidate67 := rfl

def runCandidate67 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate67 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate67,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate67 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vbmm_4") (fit : rows≤131072) (out : rows≤b "candidate_vmul_20") :
    Safety.traceSafeList (model rest) b (widthCandidate67 rows).surfaceBody s := by
  simp [widthCandidate67,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate67 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_20" ∨ rows ≤ i) :
    (runCandidate67 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate67]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_20" _ _ r i outside

#axiomsClean safeCandidate67
#axiomsClean frameCandidate67

theorem values67 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vbmm_4" off=t.mem "candidate_vbmm_4" off)
    (j : Fin rows) :
    (runOriginal67 rest rows s).val.mem "vmul_20" j.val =
      (runCandidate67 rest rows t).val.mem "candidate_vmul_20" j.val := by
  have inside := j.isLt
  simp only [runOriginal67,runCandidate67]
  rw [PointwiseScratch.dense_at rows "vmul_20" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_20" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values67

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written67 : RegionPair := ⟨"vmul_20","candidate_vmul_20",131072⟩

attribute [local irreducible] runOriginal67 runCandidate67 in
theorem pairedAt67 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vbmm_4 : 131072 ≤ limits "vbmm_4") (cap_candidate_vbmm_4 : 131072 ≤ limits "candidate_vbmm_4") (cap_vmul_20 : 131072 ≤ limits "vmul_20") (cap_candidate_vmul_20 : 131072 ≤ limits "candidate_vmul_20") (same0 : ∀ off, off < 131072 → s.mem "vbmm_4" off = t.mem "candidate_vbmm_4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal67 rows).surfaceBody (widthCandidate67 rows).surfaceBody
      ⟨"vmul_20","candidate_vmul_20",rows⟩ s t a b := by
  have leftSafe := safeOriginal67 rest rows s limits cap_vbmm_4 fit (fit.trans cap_vmul_20)
  have rightSafe := safeCandidate67 rest rows t limits cap_candidate_vbmm_4 fit (fit.trans cap_candidate_vmul_20)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal67 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate67 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_20" i=b.mem "candidate_vmul_20" i
    rw [ha,hb]
    exact values67 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal67 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate67 rest rows t r i outside

theorem pairedStage67 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_4 : 131072 ≤ limits "vbmm_4") (cap_candidate_vbmm_4 : 131072 ≤ limits "candidate_vbmm_4") (cap_vmul_20 : 131072 ≤ limits "vmul_20") (cap_candidate_vmul_20 : 131072 ≤ limits "candidate_vmul_20") (same0 : ∀ off, off < 131072 → s.mem "vbmm_4" off = t.mem "candidate_vbmm_4" off) :
    ∃ a b, StageResult (model rest) limits original67.surfaceBody candidate67.surfaceBody written67 s t a b := by
  simpa only [widthOriginal67_exact,widthCandidate67_exact,written67] using
    pairedAt67 rest limits s t 131072 (Nat.le_refl _) cap_vbmm_4 cap_candidate_vbmm_4 cap_vmul_20 cap_candidate_vmul_20 same0

#axiomsClean pairedAt67

#axiomsClean pairedStage67
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
