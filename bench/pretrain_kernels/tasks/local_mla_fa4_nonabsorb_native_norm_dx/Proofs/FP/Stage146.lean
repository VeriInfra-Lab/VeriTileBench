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

def widthOriginal146 (rows : Nat) : ComputeKernel :=
  let vmm_6_ptr : RegionName := "vmm_6"
  let vto_copy_34_ptr : RegionName := "vto_copy_34"
  triton {
    r146_z = tl.arange($(rows))
    r146_value = tl.load($(vmm_6_ptr) + ((((r146_z / $(32768)) % $(2)) * $(32768)) + (((r146_z / $(256)) % $(128)) * $(256)) + (r146_z % $(256))), dtype=tl.bfloat16)
    r146_value = r146_value.to(tl.float32)
    r146_value = tl.broadcast_to(r146_value, [$(rows)])
    tl.store($(vto_copy_34_ptr) + r146_z, r146_value)
  }

theorem widthOriginal146_exact : widthOriginal146 65536=original146 := rfl

def runOriginal146 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal146 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal146,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal146 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmm_6") (fit : rows≤65536) (out : rows≤b "vto_copy_34") :
    Safety.traceSafeList (model rest) b (widthOriginal146 rows).surfaceBody s := by
  simp [widthOriginal146,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal146 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_34" ∨ rows ≤ i) :
    (runOriginal146 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal146]
  exact DenseRoundtrip.dense_frame rows "vto_copy_34" _ _ r i outside

#axiomsClean safeOriginal146
#axiomsClean frameOriginal146

def widthCandidate146 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_6_ptr : RegionName := "candidate_vmm_6"
  let candidate_vto_copy_34_ptr : RegionName := "candidate_vto_copy_34"
  triton {
    r146_z = tl.arange($(rows))
    r146_value = tl.load($(candidate_vmm_6_ptr) + ((((r146_z / $(32768)) % $(2)) * $(32768)) + (((r146_z / $(256)) % $(128)) * $(256)) + (r146_z % $(256))), dtype=tl.bfloat16)
    r146_value = r146_value.to(tl.float32)
    r146_value = tl.broadcast_to(r146_value, [$(rows)])
    tl.store($(candidate_vto_copy_34_ptr) + r146_z, r146_value)
  }

theorem widthCandidate146_exact : widthCandidate146 65536=candidate146 := rfl

def runCandidate146 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate146 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate146,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate146 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmm_6") (fit : rows≤65536) (out : rows≤b "candidate_vto_copy_34") :
    Safety.traceSafeList (model rest) b (widthCandidate146 rows).surfaceBody s := by
  simp [widthCandidate146,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate146 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_34" ∨ rows ≤ i) :
    (runCandidate146 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate146]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_34" _ _ r i outside

#axiomsClean safeCandidate146
#axiomsClean frameCandidate146

theorem values146 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmm_6" off=t.mem "candidate_vmm_6" off)
    (j : Fin rows) :
    (runOriginal146 rest rows s).val.mem "vto_copy_34" j.val =
      (runCandidate146 rest rows t).val.mem "candidate_vto_copy_34" j.val := by
  have inside := j.isLt
  simp only [runOriginal146,runCandidate146]
  rw [PointwiseScratch.dense_at rows "vto_copy_34" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_34" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values146

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written146 : RegionPair := ⟨"vto_copy_34","candidate_vto_copy_34",65536⟩

attribute [local irreducible] runOriginal146 runCandidate146 in
theorem pairedAt146 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmm_6 : 65536 ≤ limits "vmm_6") (cap_candidate_vmm_6 : 65536 ≤ limits "candidate_vmm_6") (cap_vto_copy_34 : 65536 ≤ limits "vto_copy_34") (cap_candidate_vto_copy_34 : 65536 ≤ limits "candidate_vto_copy_34") (same0 : ∀ off, off < 65536 → s.mem "vmm_6" off = t.mem "candidate_vmm_6" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal146 rows).surfaceBody (widthCandidate146 rows).surfaceBody
      ⟨"vto_copy_34","candidate_vto_copy_34",rows⟩ s t a b := by
  have leftSafe := safeOriginal146 rest rows s limits cap_vmm_6 fit (fit.trans cap_vto_copy_34)
  have rightSafe := safeCandidate146 rest rows t limits cap_candidate_vmm_6 fit (fit.trans cap_candidate_vto_copy_34)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal146 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate146 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_34" i=b.mem "candidate_vto_copy_34" i
    rw [ha,hb]
    exact values146 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal146 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate146 rest rows t r i outside

theorem pairedStage146 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_6 : 65536 ≤ limits "vmm_6") (cap_candidate_vmm_6 : 65536 ≤ limits "candidate_vmm_6") (cap_vto_copy_34 : 65536 ≤ limits "vto_copy_34") (cap_candidate_vto_copy_34 : 65536 ≤ limits "candidate_vto_copy_34") (same0 : ∀ off, off < 65536 → s.mem "vmm_6" off = t.mem "candidate_vmm_6" off) :
    ∃ a b, StageResult (model rest) limits original146.surfaceBody candidate146.surfaceBody written146 s t a b := by
  simpa only [widthOriginal146_exact,widthCandidate146_exact,written146] using
    pairedAt146 rest limits s t 65536 (Nat.le_refl _) cap_vmm_6 cap_candidate_vmm_6 cap_vto_copy_34 cap_candidate_vto_copy_34 same0

#axiomsClean pairedAt146

#axiomsClean pairedStage146
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
