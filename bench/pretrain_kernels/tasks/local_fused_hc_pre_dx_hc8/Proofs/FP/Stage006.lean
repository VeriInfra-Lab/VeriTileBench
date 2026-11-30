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

def widthOriginal6 (rows : Nat) : ComputeKernel :=
  let vrsqrt_ptr : RegionName := "vrsqrt"
  let vmm_ptr : RegionName := "vmm"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r6_z = tl.arange($(rows))
    r6_value = (tl.load($(vmm_ptr) + ((((r6_z / $(65536)) % $(2)) * $(65536)) + (((r6_z / $(16)) % $(4096)) * $(16)) + (r6_z % $(16))), dtype=tl.float32) * tl.load($(vrsqrt_ptr) + ((((r6_z / $(65536)) % $(2)) * $(4096)) + ((r6_z / $(16)) % $(4096))), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(rows)])
    tl.store($(vmul_ptr) + r6_z, r6_value)
  }

theorem widthOriginal6_exact : widthOriginal6 131072=original6 := rfl

def runOriginal6 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal6 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal6 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "vmm") (lower1 : 8192≤b "vrsqrt") (fit : rows≤131072) (out : rows≤b "vmul") :
    Safety.traceSafeList (model rest) b (widthOriginal6 rows).surfaceBody s := by
  simp [widthOriginal6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul" ∨ rows ≤ i) :
    (runOriginal6 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal6]
  exact DenseRoundtrip.dense_frame rows "vmul" _ _ r i outside

#axiomsClean safeOriginal6
#axiomsClean frameOriginal6

def widthCandidate6 (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r6_z = tl.arange($(rows))
    r6_value = (tl.load($(candidate_vmm_ptr) + ((((r6_z / $(65536)) % $(2)) * $(65536)) + (((r6_z / $(16)) % $(4096)) * $(16)) + (r6_z % $(16))), dtype=tl.float32) * tl.load($(candidate_vrsqrt_ptr) + ((((r6_z / $(65536)) % $(2)) * $(4096)) + ((r6_z / $(16)) % $(4096))), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(rows)])
    tl.store($(candidate_vmul_ptr) + r6_z, r6_value)
  }

theorem widthCandidate6_exact : widthCandidate6 131072=candidate6 := rfl

def runCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate6 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 131072≤b "candidate_vmm") (lower1 : 8192≤b "candidate_vrsqrt") (fit : rows≤131072) (out : rows≤b "candidate_vmul") :
    Safety.traceSafeList (model rest) b (widthCandidate6 rows).surfaceBody s := by
  simp [widthCandidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate6 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul" ∨ rows ≤ i) :
    (runCandidate6 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate6]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul" _ _ r i outside

#axiomsClean safeCandidate6
#axiomsClean frameCandidate6

theorem values6 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤131072)
    (same0 : ∀ off, off<131072 → s.mem "vmm" off=t.mem "candidate_vmm" off) (same1 : ∀ off, off<8192 → s.mem "vrsqrt" off=t.mem "candidate_vrsqrt" off)
    (j : Fin rows) :
    (runOriginal6 rest rows s).val.mem "vmul" j.val =
      (runCandidate6 rest rows t).val.mem "candidate_vmul" j.val := by
  have inside := j.isLt
  simp only [runOriginal6,runCandidate6]
  rw [PointwiseScratch.dense_at rows "vmul" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values6

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written6 : RegionPair := ⟨"vmul","candidate_vmul",131072⟩

attribute [local irreducible] runOriginal6 runCandidate6 in
theorem pairedAt6 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (cap_vmm : 131072 ≤ limits "vmm") (cap_vrsqrt : 8192 ≤ limits "vrsqrt") (cap_candidate_vmm : 131072 ≤ limits "candidate_vmm") (cap_candidate_vrsqrt : 8192 ≤ limits "candidate_vrsqrt") (cap_vmul : 131072 ≤ limits "vmul") (cap_candidate_vmul : 131072 ≤ limits "candidate_vmul") (same0 : ∀ off, off < 131072 → s.mem "vmm" off = t.mem "candidate_vmm" off) (same1 : ∀ off, off < 8192 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal6 rows).surfaceBody (widthCandidate6 rows).surfaceBody
      ⟨"vmul","candidate_vmul",rows⟩ s t a b := by
  have leftSafe := safeOriginal6 rest rows s limits cap_vmm cap_vrsqrt fit (fit.trans cap_vmul)
  have rightSafe := safeCandidate6 rest rows t limits cap_candidate_vmm cap_candidate_vrsqrt fit (fit.trans cap_candidate_vmul)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal6 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate6 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul" i=b.mem "candidate_vmul" i
    rw [ha,hb]
    exact values6 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal6 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate6 rest rows t r i outside

theorem pairedStage6 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm : 131072 ≤ limits "vmm") (cap_vrsqrt : 8192 ≤ limits "vrsqrt") (cap_candidate_vmm : 131072 ≤ limits "candidate_vmm") (cap_candidate_vrsqrt : 8192 ≤ limits "candidate_vrsqrt") (cap_vmul : 131072 ≤ limits "vmul") (cap_candidate_vmul : 131072 ≤ limits "candidate_vmul") (same0 : ∀ off, off < 131072 → s.mem "vmm" off = t.mem "candidate_vmm" off) (same1 : ∀ off, off < 8192 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits original6.surfaceBody candidate6.surfaceBody written6 s t a b := by
  simpa only [widthOriginal6_exact,widthCandidate6_exact,written6] using
    pairedAt6 rest limits s t 131072 (Nat.le_refl _) cap_vmm cap_vrsqrt cap_candidate_vmm cap_candidate_vrsqrt cap_vmul cap_candidate_vmul same0 same1

#axiomsClean pairedAt6

#axiomsClean pairedStage6
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
