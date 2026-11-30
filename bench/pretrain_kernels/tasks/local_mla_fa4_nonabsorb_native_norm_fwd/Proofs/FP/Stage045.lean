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

def widthOriginal45 (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vmul_17_ptr : RegionName := "vmul_17"
  triton {
    r45_z = tl.arange($(rows))
    r45_value = (tl.load($(vmm_2_ptr) + ((((r45_z / $(4096)) % $(2)) * $(40960)) + (((r45_z / $(32)) % $(128)) * $(320)) + ((r45_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r45_value = r45_value.to(tl.bfloat16)
    r45_value = tl.broadcast_to(r45_value, [$(rows)])
    tl.store($(vmul_17_ptr) + r45_z, r45_value)
  }

theorem widthOriginal45_exact : widthOriginal45 8192=original45 := rfl

def runOriginal45 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal45 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal45,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal45 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 81920≤b "vmm_2") (fit : rows≤8192) (out : rows≤b "vmul_17") :
    Safety.traceSafeList (model rest) b (widthOriginal45 rows).surfaceBody s := by
  simp [widthOriginal45,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal45 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_17" ∨ rows ≤ i) :
    (runOriginal45 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal45]
  exact DenseRoundtrip.dense_frame rows "vmul_17" _ _ r i outside

#axiomsClean safeOriginal45
#axiomsClean frameOriginal45

def widthCandidate45 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmul_17_ptr : RegionName := "candidate_vmul_17"
  triton {
    r45_z = tl.arange($(rows))
    r45_value = (tl.load($(candidate_vmm_2_ptr) + ((((r45_z / $(4096)) % $(2)) * $(40960)) + (((r45_z / $(32)) % $(128)) * $(320)) + ((r45_z % $(32)) * $(2)) + $(257)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r45_value = r45_value.to(tl.bfloat16)
    r45_value = tl.broadcast_to(r45_value, [$(rows)])
    tl.store($(candidate_vmul_17_ptr) + r45_z, r45_value)
  }

theorem widthCandidate45_exact : widthCandidate45 8192=candidate45 := rfl

def runCandidate45 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate45 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate45,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate45 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 81920≤b "candidate_vmm_2") (fit : rows≤8192) (out : rows≤b "candidate_vmul_17") :
    Safety.traceSafeList (model rest) b (widthCandidate45 rows).surfaceBody s := by
  simp [widthCandidate45,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate45 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_17" ∨ rows ≤ i) :
    (runCandidate45 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate45]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_17" _ _ r i outside

#axiomsClean safeCandidate45
#axiomsClean frameCandidate45

theorem values45 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<81920 → s.mem "vmm_2" off=t.mem "candidate_vmm_2" off)
    (j : Fin rows) :
    (runOriginal45 rest rows s).val.mem "vmul_17" j.val =
      (runCandidate45 rest rows t).val.mem "candidate_vmul_17" j.val := by
  have inside := j.isLt
  simp only [runOriginal45,runCandidate45]
  rw [PointwiseScratch.dense_at rows "vmul_17" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_17" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values45

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written45 : RegionPair := ⟨"vmul_17","candidate_vmul_17",8192⟩

attribute [local irreducible] runOriginal45 runCandidate45 in
theorem pairedAt45 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vmul_17 : 8192 ≤ limits "vmul_17") (cap_candidate_vmul_17 : 8192 ≤ limits "candidate_vmul_17") (same0 : ∀ off, off < 81920 → s.mem "vmm_2" off = t.mem "candidate_vmm_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal45 rows).surfaceBody (widthCandidate45 rows).surfaceBody
      ⟨"vmul_17","candidate_vmul_17",rows⟩ s t a b := by
  have leftSafe := safeOriginal45 rest rows s limits cap_vmm_2 fit (fit.trans cap_vmul_17)
  have rightSafe := safeCandidate45 rest rows t limits cap_candidate_vmm_2 fit (fit.trans cap_candidate_vmul_17)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal45 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate45 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_17" i=b.mem "candidate_vmul_17" i
    rw [ha,hb]
    exact values45 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal45 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate45 rest rows t r i outside

theorem pairedStage45 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vmul_17 : 8192 ≤ limits "vmul_17") (cap_candidate_vmul_17 : 8192 ≤ limits "candidate_vmul_17") (same0 : ∀ off, off < 81920 → s.mem "vmm_2" off = t.mem "candidate_vmm_2" off) :
    ∃ a b, StageResult (model rest) limits original45.surfaceBody candidate45.surfaceBody written45 s t a b := by
  simpa only [widthOriginal45_exact,widthCandidate45_exact,written45] using
    pairedAt45 rest limits s t 8192 (Nat.le_refl _) cap_vmm_2 cap_candidate_vmm_2 cap_vmul_17 cap_candidate_vmul_17 same0

#axiomsClean pairedAt45

#axiomsClean pairedStage45
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
