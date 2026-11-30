import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal27 (rows : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vto_copy_19_ptr : RegionName := "vto_copy_19"
  triton {
    r27_z = tl.arange($(rows))
    r27_value = tl.load($(vmm_2_ptr) + ((((r27_z / $(32768)) % $(2)) * $(40960)) + (((r27_z / $(256)) % $(128)) * $(320)) + (r27_z % $(256))), dtype=tl.bfloat16)
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(rows)])
    tl.store($(vto_copy_19_ptr) + r27_z, r27_value)
  }

theorem widthOriginal27_exact : widthOriginal27 65536=original27 := rfl

def runOriginal27 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal27 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal27 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 81920≤b "vmm_2") (fit : rows≤65536) (out : rows≤b "vto_copy_19") :
    Safety.traceSafeList (model rest) b (widthOriginal27 rows).surfaceBody s := by
  simp [widthOriginal27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal27 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_19" ∨ rows ≤ i) :
    (runOriginal27 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal27]
  exact DenseRoundtrip.dense_frame rows "vto_copy_19" _ _ r i outside

#axiomsClean safeOriginal27
#axiomsClean frameOriginal27

def widthCandidate27 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vto_copy_19_ptr : RegionName := "candidate_vto_copy_19"
  triton {
    r27_z = tl.arange($(rows))
    r27_value = tl.load($(candidate_vmm_2_ptr) + ((((r27_z / $(32768)) % $(2)) * $(40960)) + (((r27_z / $(256)) % $(128)) * $(320)) + (r27_z % $(256))), dtype=tl.bfloat16)
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(rows)])
    tl.store($(candidate_vto_copy_19_ptr) + r27_z, r27_value)
  }

theorem widthCandidate27_exact : widthCandidate27 65536=candidate27 := rfl

def runCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate27 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 81920≤b "candidate_vmm_2") (fit : rows≤65536) (out : rows≤b "candidate_vto_copy_19") :
    Safety.traceSafeList (model rest) b (widthCandidate27 rows).surfaceBody s := by
  simp [widthCandidate27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_19" ∨ rows ≤ i) :
    (runCandidate27 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate27]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_19" _ _ r i outside

#axiomsClean safeCandidate27
#axiomsClean frameCandidate27

theorem values27 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<81920 → s.mem "vmm_2" off=t.mem "candidate_vmm_2" off)
    (j : Fin rows) :
    (runOriginal27 rest rows s).val.mem "vto_copy_19" j.val =
      (runCandidate27 rest rows t).val.mem "candidate_vto_copy_19" j.val := by
  have inside := j.isLt
  simp only [runOriginal27,runCandidate27]
  rw [PointwiseScratch.dense_at rows "vto_copy_19" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_19" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values27

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written27 : RegionPair := ⟨"vto_copy_19","candidate_vto_copy_19",65536⟩

attribute [local irreducible] runOriginal27 runCandidate27 in
theorem pairedAt27 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vto_copy_19 : 65536 ≤ limits "vto_copy_19") (cap_candidate_vto_copy_19 : 65536 ≤ limits "candidate_vto_copy_19") (same0 : ∀ off, off < 81920 → s.mem "vmm_2" off = t.mem "candidate_vmm_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal27 rows).surfaceBody (widthCandidate27 rows).surfaceBody
      ⟨"vto_copy_19","candidate_vto_copy_19",rows⟩ s t a b := by
  have leftSafe := safeOriginal27 rest rows s limits cap_vmm_2 fit (fit.trans cap_vto_copy_19)
  have rightSafe := safeCandidate27 rest rows t limits cap_candidate_vmm_2 fit (fit.trans cap_candidate_vto_copy_19)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal27 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate27 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_19" i=b.mem "candidate_vto_copy_19" i
    rw [ha,hb]
    exact values27 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal27 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate27 rest rows t r i outside

theorem pairedStage27 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vto_copy_19 : 65536 ≤ limits "vto_copy_19") (cap_candidate_vto_copy_19 : 65536 ≤ limits "candidate_vto_copy_19") (same0 : ∀ off, off < 81920 → s.mem "vmm_2" off = t.mem "candidate_vmm_2" off) :
    ∃ a b, StageResult (model rest) limits original27.surfaceBody candidate27.surfaceBody written27 s t a b := by
  simpa only [widthOriginal27_exact,widthCandidate27_exact,written27] using
    pairedAt27 rest limits s t 65536 (Nat.le_refl _) cap_vmm_2 cap_candidate_vmm_2 cap_vto_copy_19 cap_candidate_vto_copy_19 same0

#axiomsClean pairedAt27

#axiomsClean pairedStage27
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
