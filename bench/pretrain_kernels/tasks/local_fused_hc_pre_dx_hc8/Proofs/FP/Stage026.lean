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

def widthOriginal26 (rows : Nat) : ComputeKernel :=
  let vmm_ptr : RegionName := "vmm"
  let vadd_5_ptr : RegionName := "vadd_5"
  let vmul_10_ptr : RegionName := "vmul_10"
  triton {
    r26_z = tl.arange($(rows))
    r26_value = (tl.load($(vadd_5_ptr) + ((((r26_z / $(65536)) % $(2)) * $(65536)) + (((r26_z / $(16)) % $(4096)) * $(16)) + (r26_z % $(16))), dtype=tl.float32) * tl.load($(vmm_ptr) + ((((r26_z / $(65536)) % $(2)) * $(65536)) + (((r26_z / $(16)) % $(4096)) * $(16)) + (r26_z % $(16))), dtype=tl.float32))
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(rows)])
    tl.store($(vmul_10_ptr) + r26_z, r26_value)
  }

theorem widthOriginal26_exact : widthOriginal26 131072=original26 := rfl

def runOriginal26 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal26 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal26 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vadd_5") (lower1 : 131072≤b "vmm") (fit : rows≤131072) (out : rows≤b "vmul_10") :
    Safety.traceSafeList (model rest) b (widthOriginal26 rows).surfaceBody s := by
  simp [widthOriginal26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal26 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_10" ∨ rows ≤ i) :
    (runOriginal26 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal26]
  exact DenseRoundtrip.dense_frame rows "vmul_10" _ _ r i outside

#axiomsClean safeOriginal26
#axiomsClean frameOriginal26

def widthCandidate26 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  triton {
    r26_z = tl.arange($(rows))
    r26_value = (tl.load($(candidate_vadd_5_ptr) + ((((r26_z / $(65536)) % $(2)) * $(65536)) + (((r26_z / $(16)) % $(4096)) * $(16)) + (r26_z % $(16))), dtype=tl.float32) * tl.load($(candidate_vmm_ptr) + ((((r26_z / $(65536)) % $(2)) * $(65536)) + (((r26_z / $(16)) % $(4096)) * $(16)) + (r26_z % $(16))), dtype=tl.float32))
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(rows)])
    tl.store($(candidate_vmul_10_ptr) + r26_z, r26_value)
  }

theorem widthCandidate26_exact : widthCandidate26 131072=candidate26 := rfl

def runCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate26 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vadd_5") (lower1 : 131072≤b "candidate_vmm") (fit : rows≤131072) (out : rows≤b "candidate_vmul_10") :
    Safety.traceSafeList (model rest) b (widthCandidate26 rows).surfaceBody s := by
  simp [widthCandidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate26 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_10" ∨ rows ≤ i) :
    (runCandidate26 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate26]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_10" _ _ r i outside

#axiomsClean safeCandidate26
#axiomsClean frameCandidate26

theorem values26 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vadd_5" off=t.mem "candidate_vadd_5" off) (same1 : ∀ off, off<131072 → s.mem "vmm" off=t.mem "candidate_vmm" off)
    (j : Fin rows) :
    (runOriginal26 rest rows s).val.mem "vmul_10" j.val =
      (runCandidate26 rest rows t).val.mem "candidate_vmul_10" j.val := by
  have inside := j.isLt
  simp only [runOriginal26,runCandidate26]
  rw [PointwiseScratch.dense_at rows "vmul_10" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_10" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values26

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written26 : RegionPair := ⟨"vmul_10","candidate_vmul_10",131072⟩

attribute [local irreducible] runOriginal26 runCandidate26 in
theorem pairedAt26 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vadd_5 : 131072 ≤ limits "vadd_5") (cap_vmm : 131072 ≤ limits "vmm") (cap_candidate_vadd_5 : 131072 ≤ limits "candidate_vadd_5") (cap_candidate_vmm : 131072 ≤ limits "candidate_vmm") (cap_vmul_10 : 131072 ≤ limits "vmul_10") (cap_candidate_vmul_10 : 131072 ≤ limits "candidate_vmul_10") (same0 : ∀ off, off < 131072 → s.mem "vadd_5" off = t.mem "candidate_vadd_5" off) (same1 : ∀ off, off < 131072 → s.mem "vmm" off = t.mem "candidate_vmm" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal26 rows).surfaceBody (widthCandidate26 rows).surfaceBody
      ⟨"vmul_10","candidate_vmul_10",rows⟩ s t a b := by
  have leftSafe := safeOriginal26 rest rows s limits cap_vadd_5 cap_vmm fit (fit.trans cap_vmul_10)
  have rightSafe := safeCandidate26 rest rows t limits cap_candidate_vadd_5 cap_candidate_vmm fit (fit.trans cap_candidate_vmul_10)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal26 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate26 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_10" i=b.mem "candidate_vmul_10" i
    rw [ha,hb]
    exact values26 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal26 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate26 rest rows t r i outside

theorem pairedStage26 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_5 : 131072 ≤ limits "vadd_5") (cap_vmm : 131072 ≤ limits "vmm") (cap_candidate_vadd_5 : 131072 ≤ limits "candidate_vadd_5") (cap_candidate_vmm : 131072 ≤ limits "candidate_vmm") (cap_vmul_10 : 131072 ≤ limits "vmul_10") (cap_candidate_vmul_10 : 131072 ≤ limits "candidate_vmul_10") (same0 : ∀ off, off < 131072 → s.mem "vadd_5" off = t.mem "candidate_vadd_5" off) (same1 : ∀ off, off < 131072 → s.mem "vmm" off = t.mem "candidate_vmm" off) :
    ∃ a b, StageResult (model rest) limits original26.surfaceBody candidate26.surfaceBody written26 s t a b := by
  simpa only [widthOriginal26_exact,widthCandidate26_exact,written26] using
    pairedAt26 rest limits s t 131072 (Nat.le_refl _) cap_vadd_5 cap_vmm cap_candidate_vadd_5 cap_candidate_vmm cap_vmul_10 cap_candidate_vmul_10 same0 same1

#axiomsClean pairedAt26

#axiomsClean pairedStage26
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
