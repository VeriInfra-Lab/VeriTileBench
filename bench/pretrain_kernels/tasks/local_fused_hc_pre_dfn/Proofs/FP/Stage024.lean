import bench.pretrain_kernels.tasks.local_fused_hc_pre_dfn.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal24 (rows : Nat) : ComputeKernel :=
  let vrsqrt_ptr : RegionName := "vrsqrt"
  let vadd_5_ptr : RegionName := "vadd_5"
  let vmul_9_ptr : RegionName := "vmul_9"
  triton {
    r24_z = tl.arange($(rows))
    r24_value = (tl.load($(vadd_5_ptr) + ((((r24_z / $(32768)) % $(2)) * $(32768)) + (((r24_z / $(8)) % $(4096)) * $(8)) + (r24_z % $(8))), dtype=tl.float32) * tl.load($(vrsqrt_ptr) + ((((r24_z / $(32768)) % $(2)) * $(4096)) + ((r24_z / $(8)) % $(4096))), dtype=tl.float32))
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(rows)])
    tl.store($(vmul_9_ptr) + r24_z, r24_value)
  }

theorem widthOriginal24_exact : widthOriginal24 65536=original24 := rfl

def runOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal24 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vadd_5") (lower1 : 8192≤b "vrsqrt") (fit : rows≤65536) (out : rows≤b "vmul_9") :
    Safety.traceSafeList (model rest) b (widthOriginal24 rows).surfaceBody s := by
  simp [widthOriginal24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal24 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_9" ∨ rows ≤ i) :
    (runOriginal24 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal24]
  exact DenseRoundtrip.dense_frame rows "vmul_9" _ _ r i outside

#axiomsClean safeOriginal24
#axiomsClean frameOriginal24

def widthCandidate24 (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  triton {
    r24_z = tl.arange($(rows))
    r24_value = (tl.load($(candidate_vadd_5_ptr) + ((((r24_z / $(32768)) % $(2)) * $(32768)) + (((r24_z / $(8)) % $(4096)) * $(8)) + (r24_z % $(8))), dtype=tl.float32) * tl.load($(candidate_vrsqrt_ptr) + ((((r24_z / $(32768)) % $(2)) * $(4096)) + ((r24_z / $(8)) % $(4096))), dtype=tl.float32))
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(rows)])
    tl.store($(candidate_vmul_9_ptr) + r24_z, r24_value)
  }

theorem widthCandidate24_exact : widthCandidate24 65536=candidate24 := rfl

def runCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate24 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vadd_5") (lower1 : 8192≤b "candidate_vrsqrt") (fit : rows≤65536) (out : rows≤b "candidate_vmul_9") :
    Safety.traceSafeList (model rest) b (widthCandidate24 rows).surfaceBody s := by
  simp [widthCandidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate24 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_9" ∨ rows ≤ i) :
    (runCandidate24 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate24]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_9" _ _ r i outside

#axiomsClean safeCandidate24
#axiomsClean frameCandidate24

theorem values24 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vadd_5" off=t.mem "candidate_vadd_5" off) (same1 : ∀ off, off<8192 → s.mem "vrsqrt" off=t.mem "candidate_vrsqrt" off)
    (j : Fin rows) :
    (runOriginal24 rest rows s).val.mem "vmul_9" j.val =
      (runCandidate24 rest rows t).val.mem "candidate_vmul_9" j.val := by
  have inside := j.isLt
  simp only [runOriginal24,runCandidate24]
  rw [PointwiseScratch.dense_at rows "vmul_9" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_9" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values24

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written24 : RegionPair := ⟨"vmul_9","candidate_vmul_9",65536⟩

attribute [local irreducible] runOriginal24 runCandidate24 in
theorem pairedAt24 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vadd_5 : 65536 ≤ limits "vadd_5") (cap_vrsqrt : 8192 ≤ limits "vrsqrt") (cap_candidate_vadd_5 : 65536 ≤ limits "candidate_vadd_5") (cap_candidate_vrsqrt : 8192 ≤ limits "candidate_vrsqrt") (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (same0 : ∀ off, off < 65536 → s.mem "vadd_5" off = t.mem "candidate_vadd_5" off) (same1 : ∀ off, off < 8192 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal24 rows).surfaceBody (widthCandidate24 rows).surfaceBody
      ⟨"vmul_9","candidate_vmul_9",rows⟩ s t a b := by
  have leftSafe := safeOriginal24 rest rows s limits cap_vadd_5 cap_vrsqrt fit (fit.trans cap_vmul_9)
  have rightSafe := safeCandidate24 rest rows t limits cap_candidate_vadd_5 cap_candidate_vrsqrt fit (fit.trans cap_candidate_vmul_9)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal24 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate24 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_9" i=b.mem "candidate_vmul_9" i
    rw [ha,hb]
    exact values24 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal24 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate24 rest rows t r i outside

theorem pairedStage24 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_5 : 65536 ≤ limits "vadd_5") (cap_vrsqrt : 8192 ≤ limits "vrsqrt") (cap_candidate_vadd_5 : 65536 ≤ limits "candidate_vadd_5") (cap_candidate_vrsqrt : 8192 ≤ limits "candidate_vrsqrt") (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (same0 : ∀ off, off < 65536 → s.mem "vadd_5" off = t.mem "candidate_vadd_5" off) (same1 : ∀ off, off < 8192 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits original24.surfaceBody candidate24.surfaceBody written24 s t a b := by
  simpa only [widthOriginal24_exact,widthCandidate24_exact,written24] using
    pairedAt24 rest limits s t 65536 (Nat.le_refl _) cap_vadd_5 cap_vrsqrt cap_candidate_vadd_5 cap_candidate_vrsqrt cap_vmul_9 cap_candidate_vmul_9 same0 same1

#axiomsClean pairedAt24

#axiomsClean pairedStage24
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDfn
