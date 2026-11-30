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

def widthOriginal43 (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vmul_16_ptr : RegionName := "vmul_16"
  triton {
    r43_z = tl.arange($(rows))
    r43_value = (tl.load($(vmm_2_ptr) + ((((r43_z / $(4096)) % $(2)) * $(40960)) + (((r43_z / $(32)) % $(128)) * $(320)) + ((r43_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r43_value = r43_value.to(tl.bfloat16)
    r43_value = tl.broadcast_to(r43_value, [$(rows)])
    tl.store($(vmul_16_ptr) + r43_z, r43_value)
  }

theorem widthOriginal43_exact : widthOriginal43 8192=original43 := rfl

def runOriginal43 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal43 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal43 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 81920≤b "vmm_2") (fit : rows≤8192) (out : rows≤b "vmul_16") :
    Safety.traceSafeList (model rest) b (widthOriginal43 rows).surfaceBody s := by
  simp [widthOriginal43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal43 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_16" ∨ rows ≤ i) :
    (runOriginal43 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal43]
  exact DenseRoundtrip.dense_frame rows "vmul_16" _ _ r i outside

#axiomsClean safeOriginal43
#axiomsClean frameOriginal43

def widthCandidate43 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmul_16_ptr : RegionName := "candidate_vmul_16"
  triton {
    r43_z = tl.arange($(rows))
    r43_value = (tl.load($(candidate_vmm_2_ptr) + ((((r43_z / $(4096)) % $(2)) * $(40960)) + (((r43_z / $(32)) % $(128)) * $(320)) + ((r43_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r43_value = r43_value.to(tl.bfloat16)
    r43_value = tl.broadcast_to(r43_value, [$(rows)])
    tl.store($(candidate_vmul_16_ptr) + r43_z, r43_value)
  }

theorem widthCandidate43_exact : widthCandidate43 8192=candidate43 := rfl

def runCandidate43 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate43 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate43 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 81920≤b "candidate_vmm_2") (fit : rows≤8192) (out : rows≤b "candidate_vmul_16") :
    Safety.traceSafeList (model rest) b (widthCandidate43 rows).surfaceBody s := by
  simp [widthCandidate43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate43 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_16" ∨ rows ≤ i) :
    (runCandidate43 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate43]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_16" _ _ r i outside

#axiomsClean safeCandidate43
#axiomsClean frameCandidate43

theorem values43 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<81920 → s.mem "vmm_2" off=t.mem "candidate_vmm_2" off)
    (j : Fin rows) :
    (runOriginal43 rest rows s).val.mem "vmul_16" j.val =
      (runCandidate43 rest rows t).val.mem "candidate_vmul_16" j.val := by
  have inside := j.isLt
  simp only [runOriginal43,runCandidate43]
  rw [PointwiseScratch.dense_at rows "vmul_16" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_16" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values43

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written43 : RegionPair := ⟨"vmul_16","candidate_vmul_16",8192⟩

attribute [local irreducible] runOriginal43 runCandidate43 in
theorem pairedAt43 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vmul_16 : 8192 ≤ limits "vmul_16") (cap_candidate_vmul_16 : 8192 ≤ limits "candidate_vmul_16") (same0 : ∀ off, off < 81920 → s.mem "vmm_2" off = t.mem "candidate_vmm_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal43 rows).surfaceBody (widthCandidate43 rows).surfaceBody
      ⟨"vmul_16","candidate_vmul_16",rows⟩ s t a b := by
  have leftSafe := safeOriginal43 rest rows s limits cap_vmm_2 fit (fit.trans cap_vmul_16)
  have rightSafe := safeCandidate43 rest rows t limits cap_candidate_vmm_2 fit (fit.trans cap_candidate_vmul_16)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal43 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate43 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_16" i=b.mem "candidate_vmul_16" i
    rw [ha,hb]
    exact values43 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal43 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate43 rest rows t r i outside

theorem pairedStage43 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vmul_16 : 8192 ≤ limits "vmul_16") (cap_candidate_vmul_16 : 8192 ≤ limits "candidate_vmul_16") (same0 : ∀ off, off < 81920 → s.mem "vmm_2" off = t.mem "candidate_vmm_2" off) :
    ∃ a b, StageResult (model rest) limits original43.surfaceBody candidate43.surfaceBody written43 s t a b := by
  simpa only [widthOriginal43_exact,widthCandidate43_exact,written43] using
    pairedAt43 rest limits s t 8192 (Nat.le_refl _) cap_vmm_2 cap_candidate_vmm_2 cap_vmul_16 cap_candidate_vmul_16 same0

#axiomsClean pairedAt43

#axiomsClean pairedStage43
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
