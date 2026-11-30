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

def widthOriginal51 (rows : Nat) : ComputeKernel :=
  let vmm_1_ptr : RegionName := "vmm_1"
  let vcat_ptr : RegionName := "vcat"
  let vcat_2_ptr : RegionName := "vcat_2"
  triton {
    r51_z = tl.arange($(rows))
    r51_value = tl.where((r51_z % $(192)) < $(128), tl.load($(vmm_1_ptr) + ((((((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) / $(131072)) % $(2)) * $(196608)) + (((((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1536)) + (((((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) / $(128)) % $(8)) * $(192)) + (((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(vcat_ptr) + ((((((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) / $(65536)) % $(2)) * $(65536)) + (((((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) / $(64)) % $(8)) * $(8192)) + (((((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) / $(512)) % $(128)) * $(64)) + (((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) % $(64))), dtype=tl.bfloat16))
    r51_value = r51_value.to(tl.bfloat16)
    r51_value = tl.broadcast_to(r51_value, [$(rows)])
    tl.store($(vcat_2_ptr) + r51_z, r51_value)
  }

theorem widthOriginal51_exact : widthOriginal51 393216=original51 := rfl

def runOriginal51 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal51 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal51 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vmm_1") (lower1 : 131072≤b "vcat") (fit : rows≤393216) (out : rows≤b "vcat_2") :
    Safety.traceSafeList (model rest) b (widthOriginal51 rows).surfaceBody s := by
  simp [widthOriginal51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal51 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vcat_2" ∨ rows ≤ i) :
    (runOriginal51 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal51]
  exact DenseRoundtrip.dense_frame rows "vcat_2" _ _ r i outside

#axiomsClean safeOriginal51
#axiomsClean frameOriginal51

def widthCandidate51 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  triton {
    r51_z = tl.arange($(rows))
    r51_value = tl.where((r51_z % $(192)) < $(128), tl.load($(candidate_vmm_1_ptr) + ((((((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) / $(131072)) % $(2)) * $(196608)) + (((((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1536)) + (((((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) / $(128)) % $(8)) * $(192)) + (((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vcat_ptr) + ((((((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) / $(65536)) % $(2)) * $(65536)) + (((((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) / $(64)) % $(8)) * $(8192)) + (((((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) / $(512)) % $(128)) * $(64)) + (((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) % $(64))), dtype=tl.bfloat16))
    r51_value = r51_value.to(tl.bfloat16)
    r51_value = tl.broadcast_to(r51_value, [$(rows)])
    tl.store($(candidate_vcat_2_ptr) + r51_z, r51_value)
  }

theorem widthCandidate51_exact : widthCandidate51 393216=candidate51 := rfl

def runCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate51 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vmm_1") (lower1 : 131072≤b "candidate_vcat") (fit : rows≤393216) (out : rows≤b "candidate_vcat_2") :
    Safety.traceSafeList (model rest) b (widthCandidate51 rows).surfaceBody s := by
  simp [widthCandidate51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_2" ∨ rows ≤ i) :
    (runCandidate51 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate51]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_2" _ _ r i outside

#axiomsClean safeCandidate51
#axiomsClean frameCandidate51

theorem values51 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤393216)
    (same0 : ∀ off, off<393216 → s.mem "vmm_1" off=t.mem "candidate_vmm_1" off) (same1 : ∀ off, off<131072 → s.mem "vcat" off=t.mem "candidate_vcat" off)
    (j : Fin rows) :
    (runOriginal51 rest rows s).val.mem "vcat_2" j.val =
      (runCandidate51 rest rows t).val.mem "candidate_vcat_2" j.val := by
  have inside := j.isLt
  simp only [runOriginal51,runCandidate51]
  rw [PointwiseScratch.dense_at rows "vcat_2" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vcat_2" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values51

end
end VeriTile.Triton.FP.FA4NativeNorm.Forward

namespace VeriTile.Triton.FP.FA4NativeNorm.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written51 : RegionPair := ⟨"vcat_2","candidate_vcat_2",393216⟩

attribute [local irreducible] runOriginal51 runCandidate51 in
theorem pairedAt51 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 393216) (cap_vmm_1 : 393216 ≤ limits "vmm_1") (cap_vcat : 131072 ≤ limits "vcat") (cap_candidate_vmm_1 : 393216 ≤ limits "candidate_vmm_1") (cap_candidate_vcat : 131072 ≤ limits "candidate_vcat") (cap_vcat_2 : 393216 ≤ limits "vcat_2") (cap_candidate_vcat_2 : 393216 ≤ limits "candidate_vcat_2") (same0 : ∀ off, off < 393216 → s.mem "vmm_1" off = t.mem "candidate_vmm_1" off) (same1 : ∀ off, off < 131072 → s.mem "vcat" off = t.mem "candidate_vcat" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal51 rows).surfaceBody (widthCandidate51 rows).surfaceBody
      ⟨"vcat_2","candidate_vcat_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal51 rest rows s limits cap_vmm_1 cap_vcat fit (fit.trans cap_vcat_2)
  have rightSafe := safeCandidate51 rest rows t limits cap_candidate_vmm_1 cap_candidate_vcat fit (fit.trans cap_candidate_vcat_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal51 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate51 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vcat_2" i=b.mem "candidate_vcat_2" i
    rw [ha,hb]
    exact values51 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal51 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate51 rest rows t r i outside

theorem pairedStage51 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_1 : 393216 ≤ limits "vmm_1") (cap_vcat : 131072 ≤ limits "vcat") (cap_candidate_vmm_1 : 393216 ≤ limits "candidate_vmm_1") (cap_candidate_vcat : 131072 ≤ limits "candidate_vcat") (cap_vcat_2 : 393216 ≤ limits "vcat_2") (cap_candidate_vcat_2 : 393216 ≤ limits "candidate_vcat_2") (same0 : ∀ off, off < 393216 → s.mem "vmm_1" off = t.mem "candidate_vmm_1" off) (same1 : ∀ off, off < 131072 → s.mem "vcat" off = t.mem "candidate_vcat" off) :
    ∃ a b, StageResult (model rest) limits original51.surfaceBody candidate51.surfaceBody written51 s t a b := by
  simpa only [widthOriginal51_exact,widthCandidate51_exact,written51] using
    pairedAt51 rest limits s t 393216 (Nat.le_refl _) cap_vmm_1 cap_vcat cap_candidate_vmm_1 cap_candidate_vcat cap_vcat_2 cap_candidate_vcat_2 same0 same1

#axiomsClean pairedAt51

#axiomsClean pairedStage51
end
end VeriTile.Triton.FP.FA4NativeNorm.Forward
