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

def widthOriginal149 (rows : Nat) : ComputeKernel :=
  let vrsqrt_ptr : RegionName := "vrsqrt"
  let vmul_38_ptr : RegionName := "vmul_38"
  let vmul_40_ptr : RegionName := "vmul_40"
  triton {
    r149_z = tl.arange($(rows))
    r149_value = (tl.load($(vmul_38_ptr) + ((((r149_z / $(32768)) % $(2)) * $(32768)) + (((r149_z / $(256)) % $(128)) * $(256)) + (r149_z % $(256))), dtype=tl.float32) * tl.load($(vrsqrt_ptr) + ((((r149_z / $(32768)) % $(2)) * $(128)) + ((r149_z / $(256)) % $(128))), dtype=tl.float32))
    r149_value = r149_value.to(tl.float32)
    r149_value = tl.broadcast_to(r149_value, [$(rows)])
    tl.store($(vmul_40_ptr) + r149_z, r149_value)
  }

theorem widthOriginal149_exact : widthOriginal149 65536=original149 := rfl

def runOriginal149 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal149 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal149,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal149 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_38") (lower1 : 256≤b "vrsqrt") (fit : rows≤65536) (out : rows≤b "vmul_40") :
    Safety.traceSafeList (model rest) b (widthOriginal149 rows).surfaceBody s := by
  simp [widthOriginal149,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal149 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_40" ∨ rows ≤ i) :
    (runOriginal149 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal149]
  exact DenseRoundtrip.dense_frame rows "vmul_40" _ _ r i outside

#axiomsClean safeOriginal149
#axiomsClean frameOriginal149

def widthCandidate149 (rows : Nat) : ComputeKernel :=
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  let candidate_vmul_38_ptr : RegionName := "candidate_vmul_38"
  let candidate_vmul_40_ptr : RegionName := "candidate_vmul_40"
  triton {
    r149_z = tl.arange($(rows))
    r149_value = (tl.load($(candidate_vmul_38_ptr) + ((((r149_z / $(32768)) % $(2)) * $(32768)) + (((r149_z / $(256)) % $(128)) * $(256)) + (r149_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vrsqrt_ptr) + ((((r149_z / $(32768)) % $(2)) * $(128)) + ((r149_z / $(256)) % $(128))), dtype=tl.float32))
    r149_value = r149_value.to(tl.float32)
    r149_value = tl.broadcast_to(r149_value, [$(rows)])
    tl.store($(candidate_vmul_40_ptr) + r149_z, r149_value)
  }

theorem widthCandidate149_exact : widthCandidate149 65536=candidate149 := rfl

def runCandidate149 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate149 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate149,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate149 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_38") (lower1 : 256≤b "candidate_vrsqrt") (fit : rows≤65536) (out : rows≤b "candidate_vmul_40") :
    Safety.traceSafeList (model rest) b (widthCandidate149 rows).surfaceBody s := by
  simp [widthCandidate149,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate149 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_40" ∨ rows ≤ i) :
    (runCandidate149 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate149]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_40" _ _ r i outside

#axiomsClean safeCandidate149
#axiomsClean frameCandidate149

theorem values149 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vmul_38" off=t.mem "candidate_vmul_38" off) (same1 : ∀ off, off<256 → s.mem "vrsqrt" off=t.mem "candidate_vrsqrt" off)
    (j : Fin rows) :
    (runOriginal149 rest rows s).val.mem "vmul_40" j.val =
      (runCandidate149 rest rows t).val.mem "candidate_vmul_40" j.val := by
  have inside := j.isLt
  simp only [runOriginal149,runCandidate149]
  rw [PointwiseScratch.dense_at rows "vmul_40" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_40" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values149

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written149 : RegionPair := ⟨"vmul_40","candidate_vmul_40",65536⟩

attribute [local irreducible] runOriginal149 runCandidate149 in
theorem pairedAt149 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_38 : 65536 ≤ limits "vmul_38") (cap_vrsqrt : 256 ≤ limits "vrsqrt") (cap_candidate_vmul_38 : 65536 ≤ limits "candidate_vmul_38") (cap_candidate_vrsqrt : 256 ≤ limits "candidate_vrsqrt") (cap_vmul_40 : 65536 ≤ limits "vmul_40") (cap_candidate_vmul_40 : 65536 ≤ limits "candidate_vmul_40") (same0 : ∀ off, off < 65536 → s.mem "vmul_38" off = t.mem "candidate_vmul_38" off) (same1 : ∀ off, off < 256 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal149 rows).surfaceBody (widthCandidate149 rows).surfaceBody
      ⟨"vmul_40","candidate_vmul_40",rows⟩ s t a b := by
  have leftSafe := safeOriginal149 rest rows s limits cap_vmul_38 cap_vrsqrt fit (fit.trans cap_vmul_40)
  have rightSafe := safeCandidate149 rest rows t limits cap_candidate_vmul_38 cap_candidate_vrsqrt fit (fit.trans cap_candidate_vmul_40)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal149 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate149 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_40" i=b.mem "candidate_vmul_40" i
    rw [ha,hb]
    exact values149 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal149 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate149 rest rows t r i outside

theorem pairedStage149 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_38 : 65536 ≤ limits "vmul_38") (cap_vrsqrt : 256 ≤ limits "vrsqrt") (cap_candidate_vmul_38 : 65536 ≤ limits "candidate_vmul_38") (cap_candidate_vrsqrt : 256 ≤ limits "candidate_vrsqrt") (cap_vmul_40 : 65536 ≤ limits "vmul_40") (cap_candidate_vmul_40 : 65536 ≤ limits "candidate_vmul_40") (same0 : ∀ off, off < 65536 → s.mem "vmul_38" off = t.mem "candidate_vmul_38" off) (same1 : ∀ off, off < 256 → s.mem "vrsqrt" off = t.mem "candidate_vrsqrt" off) :
    ∃ a b, StageResult (model rest) limits original149.surfaceBody candidate149.surfaceBody written149 s t a b := by
  simpa only [widthOriginal149_exact,widthCandidate149_exact,written149] using
    pairedAt149 rest limits s t 65536 (Nat.le_refl _) cap_vmul_38 cap_vrsqrt cap_candidate_vmul_38 cap_candidate_vrsqrt cap_vmul_40 cap_candidate_vmul_40 same0 same1

#axiomsClean pairedAt149

#axiomsClean pairedStage149
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
