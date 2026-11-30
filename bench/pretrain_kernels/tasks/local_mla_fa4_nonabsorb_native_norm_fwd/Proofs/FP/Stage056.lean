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

def widthOriginal56 (rows : Nat) : ComputeKernel :=
  let vbmm_2_ptr : RegionName := "vbmm_2"
  let vmul_19_ptr : RegionName := "vmul_19"
  triton {
    r56_z = tl.arange($(rows))
    r56_value = (tl.load($(vbmm_2_ptr) + ((((r56_z / $(16384)) % $(8)) * $(16384)) + (((r56_z / $(128)) % $(128)) * $(128)) + (r56_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
    r56_value = r56_value.to(tl.float32)
    r56_value = tl.broadcast_to(r56_value, [$(rows)])
    tl.store($(vmul_19_ptr) + r56_z, r56_value)
  }

theorem widthOriginal56_exact : widthOriginal56 131072=original56 := rfl

def runOriginal56 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal56 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal56,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal56 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vbmm_2") (fit : rows≤131072) (out : rows≤b "vmul_19") :
    Safety.traceSafeList (model rest) b (widthOriginal56 rows).surfaceBody s := by
  simp [widthOriginal56,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal56 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_19" ∨ rows ≤ i) :
    (runOriginal56 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal56]
  exact DenseRoundtrip.dense_frame rows "vmul_19" _ _ r i outside

#axiomsClean safeOriginal56
#axiomsClean frameOriginal56

def widthCandidate56 (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  let candidate_vmul_19_ptr : RegionName := "candidate_vmul_19"
  triton {
    r56_z = tl.arange($(rows))
    r56_value = (tl.load($(candidate_vbmm_2_ptr) + ((((r56_z / $(16384)) % $(8)) * $(16384)) + (((r56_z / $(128)) % $(128)) * $(128)) + (r56_z % $(128))), dtype=tl.float32) * 0.07216878364870322)
    r56_value = r56_value.to(tl.float32)
    r56_value = tl.broadcast_to(r56_value, [$(rows)])
    tl.store($(candidate_vmul_19_ptr) + r56_z, r56_value)
  }

theorem widthCandidate56_exact : widthCandidate56 131072=candidate56 := rfl

def runCandidate56 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate56 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate56,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate56 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vbmm_2") (fit : rows≤131072) (out : rows≤b "candidate_vmul_19") :
    Safety.traceSafeList (model rest) b (widthCandidate56 rows).surfaceBody s := by
  simp [widthCandidate56,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate56 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_19" ∨ rows ≤ i) :
    (runCandidate56 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate56]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_19" _ _ r i outside

#axiomsClean safeCandidate56
#axiomsClean frameCandidate56

theorem values56 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vbmm_2" off=t.mem "candidate_vbmm_2" off)
    (j : Fin rows) :
    (runOriginal56 rest rows s).val.mem "vmul_19" j.val =
      (runCandidate56 rest rows t).val.mem "candidate_vmul_19" j.val := by
  have inside := j.isLt
  simp only [runOriginal56,runCandidate56]
  rw [PointwiseScratch.dense_at rows "vmul_19" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_19" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values56

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written56 : RegionPair := ⟨"vmul_19","candidate_vmul_19",131072⟩

attribute [local irreducible] runOriginal56 runCandidate56 in
theorem pairedAt56 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vbmm_2 : 131072 ≤ limits "vbmm_2") (cap_candidate_vbmm_2 : 131072 ≤ limits "candidate_vbmm_2") (cap_vmul_19 : 131072 ≤ limits "vmul_19") (cap_candidate_vmul_19 : 131072 ≤ limits "candidate_vmul_19") (same0 : ∀ off, off < 131072 → s.mem "vbmm_2" off = t.mem "candidate_vbmm_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal56 rows).surfaceBody (widthCandidate56 rows).surfaceBody
      ⟨"vmul_19","candidate_vmul_19",rows⟩ s t a b := by
  have leftSafe := safeOriginal56 rest rows s limits cap_vbmm_2 fit (fit.trans cap_vmul_19)
  have rightSafe := safeCandidate56 rest rows t limits cap_candidate_vbmm_2 fit (fit.trans cap_candidate_vmul_19)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal56 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate56 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_19" i=b.mem "candidate_vmul_19" i
    rw [ha,hb]
    exact values56 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal56 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate56 rest rows t r i outside

theorem pairedStage56 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_2 : 131072 ≤ limits "vbmm_2") (cap_candidate_vbmm_2 : 131072 ≤ limits "candidate_vbmm_2") (cap_vmul_19 : 131072 ≤ limits "vmul_19") (cap_candidate_vmul_19 : 131072 ≤ limits "candidate_vmul_19") (same0 : ∀ off, off < 131072 → s.mem "vbmm_2" off = t.mem "candidate_vbmm_2" off) :
    ∃ a b, StageResult (model rest) limits original56.surfaceBody candidate56.surfaceBody written56 s t a b := by
  simpa only [widthOriginal56_exact,widthCandidate56_exact,written56] using
    pairedAt56 rest limits s t 131072 (Nat.le_refl _) cap_vbmm_2 cap_candidate_vbmm_2 cap_vmul_19 cap_candidate_vmul_19 same0

#axiomsClean pairedAt56

#axiomsClean pairedStage56
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
