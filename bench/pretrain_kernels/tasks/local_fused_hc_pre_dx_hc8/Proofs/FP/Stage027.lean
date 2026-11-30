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

def widthOriginal27 (rows : Nat) : ComputeKernel :=
  let vrsqrt_ptr : RegionName := "vrsqrt"
  let vadd_5_ptr : RegionName := "vadd_5"
  let vmul_11_ptr : RegionName := "vmul_11"
  triton {
    r27_z = tl.arange($(rows))
    r27_value = (tl.load($(vadd_5_ptr) + ((((r27_z / $(65536)) % $(2)) * $(65536)) + (((r27_z / $(16)) % $(4096)) * $(16)) + (r27_z % $(16))), dtype=tl.float32) * tl.load($(vrsqrt_ptr) + ((((r27_z / $(65536)) % $(2)) * $(4096)) + ((r27_z / $(16)) % $(4096))), dtype=tl.float32))
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(rows)])
    tl.store($(vmul_11_ptr) + r27_z, r27_value)
  }

theorem widthOriginal27_exact : widthOriginal27 131072=original27 := rfl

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
    (lower0 : 131072≤b "vadd_5") (lower1 : 8192≤b "vrsqrt") (fit : rows≤131072) (out : rows≤b "vmul_11") :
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameOriginal27 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_11" ∨ rows ≤ i) :
    (runOriginal27 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal27]
  exact DenseRoundtrip.dense_frame rows "vmul_11" _ _ r i outside

#axiomsClean safeOriginal27
#axiomsClean frameOriginal27

def widthCandidate27 (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  let candidate_vmul_11_ptr : RegionName := "candidate_vmul_11"
  triton {
    r27_z = tl.arange($(rows))
    r27_value = (tl.load($(candidate_vadd_5_ptr) + ((((r27_z / $(65536)) % $(2)) * $(65536)) + (((r27_z / $(16)) % $(4096)) * $(16)) + (r27_z % $(16))), dtype=tl.float32) * tl.load($(candidate_vrsqrt_ptr) + ((((r27_z / $(65536)) % $(2)) * $(4096)) + ((r27_z / $(16)) % $(4096))), dtype=tl.float32))
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(rows)])
    tl.store($(candidate_vmul_11_ptr) + r27_z, r27_value)
  }

theorem widthCandidate27_exact : widthCandidate27 131072=candidate27 := rfl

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
    (lower0 : 131072≤b "candidate_vadd_5") (lower1 : 8192≤b "candidate_vrsqrt") (fit : rows≤131072) (out : rows≤b "candidate_vmul_11") :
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
    | refine Nat.lt_of_lt_of_le ?_ lower1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate27 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_11" ∨ rows ≤ i) :
    (runCandidate27 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate27]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_11" _ _ r i outside

#axiomsClean safeCandidate27
#axiomsClean frameCandidate27

theorem values27 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vadd_5" off=t.mem "candidate_vadd_5" off) (same1 : ∀ off, off<8192 → s.mem "vrsqrt" off=t.mem "candidate_vrsqrt" off)
    (j : Fin rows) :
    (runOriginal27 rest rows s).val.mem "vmul_11" j.val =
      (runCandidate27 rest rows t).val.mem "candidate_vmul_11" j.val := by
  have inside := j.isLt
  simp only [runOriginal27,runCandidate27]
  rw [PointwiseScratch.dense_at rows "vmul_11" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_11" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values27

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written27 : RegionPair := ⟨"vmul_11","candidate_vmul_11",131072⟩

attribute [local irreducible] runOriginal27 runCandidate27 in
theorem pairedAt27 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vadd_5 : 131072 ≤ limits "vadd_5") (cap_vrsqrt : 8192 ≤ limits "vrsqrt") (cap_candidate_vadd_5 : 131072 ≤ limits "candidate_vadd_5") (cap_candidate_vrsqrt : 8192 ≤ limits "candidate_vrsqrt") (cap_vmul_11 : 131072 ≤ limits "vmul_11") (cap_candidate_vmul_11 : 131072 ≤ limits "candidate_vmul_11") (same0 : ∀ off, off < 131072 → s.mem "vadd_5" off = t.mem "candidate_vadd_5" off) (same1 : ∀ off, off < 8192 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal27 rows).surfaceBody (widthCandidate27 rows).surfaceBody
      ⟨"vmul_11","candidate_vmul_11",rows⟩ s t a b := by
  have leftSafe := safeOriginal27 rest rows s limits cap_vadd_5 cap_vrsqrt fit (fit.trans cap_vmul_11)
  have rightSafe := safeCandidate27 rest rows t limits cap_candidate_vadd_5 cap_candidate_vrsqrt fit (fit.trans cap_candidate_vmul_11)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal27 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate27 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_11" i=b.mem "candidate_vmul_11" i
    rw [ha,hb]
    exact values27 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal27 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate27 rest rows t r i outside

theorem pairedStage27 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_5 : 131072 ≤ limits "vadd_5") (cap_vrsqrt : 8192 ≤ limits "vrsqrt") (cap_candidate_vadd_5 : 131072 ≤ limits "candidate_vadd_5") (cap_candidate_vrsqrt : 8192 ≤ limits "candidate_vrsqrt") (cap_vmul_11 : 131072 ≤ limits "vmul_11") (cap_candidate_vmul_11 : 131072 ≤ limits "candidate_vmul_11") (same0 : ∀ off, off < 131072 → s.mem "vadd_5" off = t.mem "candidate_vadd_5" off) (same1 : ∀ off, off < 8192 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits original27.surfaceBody candidate27.surfaceBody written27 s t a b := by
  simpa only [widthOriginal27_exact,widthCandidate27_exact,written27] using
    pairedAt27 rest limits s t 131072 (Nat.le_refl _) cap_vadd_5 cap_vrsqrt cap_candidate_vadd_5 cap_candidate_vrsqrt cap_vmul_11 cap_candidate_vmul_11 same0 same1

#axiomsClean pairedAt27

#axiomsClean pairedStage27
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
