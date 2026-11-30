import bench.pretrain_kernels.tasks.local_fused_hc_head_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal12 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vadd_2_ptr : RegionName := "vadd_2"
  let vmul_3_ptr : RegionName := "vmul_3"
  triton {
    r12_z = tl.arange($(rows))
    r12_value = (tl.load($(vadd_2_ptr) + ((((r12_z / $(33554432)) % $(2)) * $(16384)) + (((r12_z / $(8192)) % $(4096)) * $(4)) + ((r12_z / $(2048)) % $(4))), dtype=tl.float32) * tl.load($(vto_copy_ptr) + ((((r12_z / $(33554432)) % $(2)) * $(33554432)) + (((r12_z / $(8192)) % $(4096)) * $(8192)) + (((r12_z / $(2048)) % $(4)) * $(2048)) + (r12_z % $(2048))), dtype=tl.float32))
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(vmul_3_ptr) + r12_z, r12_value)
  }

theorem widthOriginal12_exact : widthOriginal12 67108864=original12 := rfl

def runOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "vadd_2") (lower1 : 67108864≤b "vto_copy") (fit : rows≤67108864) (out : rows≤b "vmul_3") :
    Safety.traceSafeList (model rest) b (widthOriginal12 rows).surfaceBody s := by
  simp [widthOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_3" ∨ rows ≤ i) :
    (runOriginal12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal12]
  exact DenseRoundtrip.dense_frame rows "vmul_3" _ _ r i outside

#axiomsClean safeOriginal12
#axiomsClean frameOriginal12

def widthCandidate12 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  triton {
    r12_z = tl.arange($(rows))
    r12_value = (tl.load($(candidate_vadd_2_ptr) + ((((r12_z / $(33554432)) % $(2)) * $(16384)) + (((r12_z / $(8192)) % $(4096)) * $(4)) + ((r12_z / $(2048)) % $(4))), dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + ((((r12_z / $(33554432)) % $(2)) * $(33554432)) + (((r12_z / $(8192)) % $(4096)) * $(8192)) + (((r12_z / $(2048)) % $(4)) * $(2048)) + (r12_z % $(2048))), dtype=tl.float32))
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(rows)])
    tl.store($(candidate_vmul_3_ptr) + r12_z, r12_value)
  }

theorem widthCandidate12_exact : widthCandidate12 67108864=candidate12 := rfl

def runCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 32768≤b "candidate_vadd_2") (lower1 : 67108864≤b "candidate_vto_copy") (fit : rows≤67108864) (out : rows≤b "candidate_vmul_3") :
    Safety.traceSafeList (model rest) b (widthCandidate12 rows).surfaceBody s := by
  simp [widthCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_3" ∨ rows ≤ i) :
    (runCandidate12 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate12]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_3" _ _ r i outside

#axiomsClean safeCandidate12
#axiomsClean frameCandidate12

theorem values12 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤67108864)
    (same0 : ∀ off, off<32768 → s.mem "vadd_2" off=t.mem "candidate_vadd_2" off) (same1 : ∀ off, off<67108864 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off)
    (j : Fin rows) :
    (runOriginal12 rest rows s).val.mem "vmul_3" j.val =
      (runCandidate12 rest rows t).val.mem "candidate_vmul_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal12,runCandidate12]
  rw [PointwiseScratch.dense_at rows "vmul_3" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values12

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written12 : RegionPair := ⟨"vmul_3","candidate_vmul_3",67108864⟩

attribute [local irreducible] runOriginal12 runCandidate12 in
theorem pairedAt12 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 67108864) (cap_vadd_2 : 32768 ≤ limits "vadd_2") (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_candidate_vadd_2 : 32768 ≤ limits "candidate_vadd_2") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (cap_vmul_3 : 67108864 ≤ limits "vmul_3") (cap_candidate_vmul_3 : 67108864 ≤ limits "candidate_vmul_3") (same0 : ∀ off, off < 32768 → s.mem "vadd_2" off = t.mem "candidate_vadd_2" off) (same1 : ∀ off, off < 67108864 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal12 rows).surfaceBody (widthCandidate12 rows).surfaceBody
      ⟨"vmul_3","candidate_vmul_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal12 rest rows s limits cap_vadd_2 cap_vto_copy fit (fit.trans cap_vmul_3)
  have rightSafe := safeCandidate12 rest rows t limits cap_candidate_vadd_2 cap_candidate_vto_copy fit (fit.trans cap_candidate_vmul_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal12 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate12 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_3" i=b.mem "candidate_vmul_3" i
    rw [ha,hb]
    exact values12 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal12 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate12 rest rows t r i outside

theorem pairedStage12 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_2 : 32768 ≤ limits "vadd_2") (cap_vto_copy : 67108864 ≤ limits "vto_copy") (cap_candidate_vadd_2 : 32768 ≤ limits "candidate_vadd_2") (cap_candidate_vto_copy : 67108864 ≤ limits "candidate_vto_copy") (cap_vmul_3 : 67108864 ≤ limits "vmul_3") (cap_candidate_vmul_3 : 67108864 ≤ limits "candidate_vmul_3") (same0 : ∀ off, off < 32768 → s.mem "vadd_2" off = t.mem "candidate_vadd_2" off) (same1 : ∀ off, off < 67108864 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits original12.surfaceBody candidate12.surfaceBody written12 s t a b := by
  simpa only [widthOriginal12_exact,widthCandidate12_exact,written12] using
    pairedAt12 rest limits s t 67108864 (Nat.le_refl _) cap_vadd_2 cap_vto_copy cap_candidate_vadd_2 cap_candidate_vto_copy cap_vmul_3 cap_candidate_vmul_3 same0 same1

#axiomsClean pairedAt12

#axiomsClean pairedStage12
end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
