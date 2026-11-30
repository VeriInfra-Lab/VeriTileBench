import bench.pretrain_kernels.tasks.local_fused_hc_head_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal13 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vmul_4_ptr : RegionName := "vmul_4"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = (tl.load($(vto_copy_2_ptr) + ((((r13_z / $(67108864)) % $(2)) * $(8388608)) + (((r13_z / $(16384)) % $(4096)) * $(2048)) + (r13_z % $(2048))), dtype=tl.float32) * tl.load($(vto_copy_ptr) + ((((r13_z / $(67108864)) % $(2)) * $(67108864)) + (((r13_z / $(16384)) % $(4096)) * $(16384)) + (((r13_z / $(2048)) % $(8)) * $(2048)) + (r13_z % $(2048))), dtype=tl.float32))
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(vmul_4_ptr) + r13_z, r13_value)
  }

theorem widthOriginal13_exact : widthOriginal13 134217728=original13 := rfl

def runOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16777216≤b "vto_copy_2") (lower1 : 134217728≤b "vto_copy") (fit : rows≤134217728) (out : rows≤b "vmul_4") :
    Safety.traceSafeList (model rest) b (widthOriginal13 rows).surfaceBody s := by
  simp [widthOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_4" ∨ rows ≤ i) :
    (runOriginal13 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal13]
  exact DenseRoundtrip.dense_frame rows "vmul_4" _ _ r i outside

#axiomsClean safeOriginal13
#axiomsClean frameOriginal13

def widthCandidate13 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  triton {
    r13_z = tl.arange($(rows))
    r13_value = (tl.load($(candidate_vto_copy_2_ptr) + ((((r13_z / $(67108864)) % $(2)) * $(8388608)) + (((r13_z / $(16384)) % $(4096)) * $(2048)) + (r13_z % $(2048))), dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + ((((r13_z / $(67108864)) % $(2)) * $(67108864)) + (((r13_z / $(16384)) % $(4096)) * $(16384)) + (((r13_z / $(2048)) % $(8)) * $(2048)) + (r13_z % $(2048))), dtype=tl.float32))
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(rows)])
    tl.store($(candidate_vmul_4_ptr) + r13_z, r13_value)
  }

theorem widthCandidate13_exact : widthCandidate13 134217728=candidate13 := rfl

def runCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16777216≤b "candidate_vto_copy_2") (lower1 : 134217728≤b "candidate_vto_copy") (fit : rows≤134217728) (out : rows≤b "candidate_vmul_4") :
    Safety.traceSafeList (model rest) b (widthCandidate13 rows).surfaceBody s := by
  simp [widthCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate13 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_4" ∨ rows ≤ i) :
    (runCandidate13 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate13]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_4" _ _ r i outside

#axiomsClean safeCandidate13
#axiomsClean frameCandidate13

theorem values13 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤134217728)
    (same0 : ∀ off, off<16777216 → s.mem "vto_copy_2" off=t.mem "candidate_vto_copy_2" off) (same1 : ∀ off, off<134217728 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off)
    (j : Fin rows) :
    (runOriginal13 rest rows s).val.mem "vmul_4" j.val =
      (runCandidate13 rest rows t).val.mem "candidate_vmul_4" j.val := by
  have inside := j.isLt
  simp only [runOriginal13,runCandidate13]
  rw [PointwiseScratch.dense_at rows "vmul_4" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_4" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values13

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written13 : RegionPair := ⟨"vmul_4","candidate_vmul_4",134217728⟩

attribute [local irreducible] runOriginal13 runCandidate13 in
theorem pairedAt13 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 134217728) (cap_vto_copy_2 : 16777216 ≤ limits "vto_copy_2") (cap_vto_copy : 134217728 ≤ limits "vto_copy") (cap_candidate_vto_copy_2 : 16777216 ≤ limits "candidate_vto_copy_2") (cap_candidate_vto_copy : 134217728 ≤ limits "candidate_vto_copy") (cap_vmul_4 : 134217728 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 134217728 ≤ limits "candidate_vmul_4") (same0 : ∀ off, off < 16777216 → s.mem "vto_copy_2" off = t.mem "candidate_vto_copy_2" off) (same1 : ∀ off, off < 134217728 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal13 rows).surfaceBody (widthCandidate13 rows).surfaceBody
      ⟨"vmul_4","candidate_vmul_4",rows⟩ s t a b := by
  have leftSafe := safeOriginal13 rest rows s limits cap_vto_copy_2 cap_vto_copy fit (fit.trans cap_vmul_4)
  have rightSafe := safeCandidate13 rest rows t limits cap_candidate_vto_copy_2 cap_candidate_vto_copy fit (fit.trans cap_candidate_vmul_4)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal13 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate13 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_4" i=b.mem "candidate_vmul_4" i
    rw [ha,hb]
    exact values13 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal13 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate13 rest rows t r i outside

theorem pairedStage13 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_2 : 16777216 ≤ limits "vto_copy_2") (cap_vto_copy : 134217728 ≤ limits "vto_copy") (cap_candidate_vto_copy_2 : 16777216 ≤ limits "candidate_vto_copy_2") (cap_candidate_vto_copy : 134217728 ≤ limits "candidate_vto_copy") (cap_vmul_4 : 134217728 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 134217728 ≤ limits "candidate_vmul_4") (same0 : ∀ off, off < 16777216 → s.mem "vto_copy_2" off = t.mem "candidate_vto_copy_2" off) (same1 : ∀ off, off < 134217728 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits original13.surfaceBody candidate13.surfaceBody written13 s t a b := by
  simpa only [widthOriginal13_exact,widthCandidate13_exact,written13] using
    pairedAt13 rest limits s t 134217728 (Nat.le_refl _) cap_vto_copy_2 cap_vto_copy cap_candidate_vto_copy_2 cap_candidate_vto_copy cap_vmul_4 cap_candidate_vmul_4 same0 same1

#axiomsClean pairedAt13

#axiomsClean pairedStage13
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDxHc8
