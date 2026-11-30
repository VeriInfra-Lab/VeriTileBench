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

def widthOriginal137 (rows : Nat) : ComputeKernel :=
  let vmul_35_ptr : RegionName := "vmul_35"
  let vdiv_ptr : RegionName := "vdiv"
  triton {
    r137_z = tl.arange($(rows))
    r137_value = (tl.load($(vmul_35_ptr) + ((((r137_z / $(32768)) % $(2)) * $(128)) + ((r137_z / $(256)) % $(128))), dtype=tl.float32) / 256.0)
    r137_value = r137_value.to(tl.float32)
    r137_value = tl.broadcast_to(r137_value, [$(rows)])
    tl.store($(vdiv_ptr) + r137_z, r137_value)
  }

theorem widthOriginal137_exact : widthOriginal137 65536=original137 := rfl

def runOriginal137 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal137 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal137,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal137 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "vmul_35") (fit : rows≤65536) (out : rows≤b "vdiv") :
    Safety.traceSafeList (model rest) b (widthOriginal137 rows).surfaceBody s := by
  simp [widthOriginal137,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal137 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vdiv" ∨ rows ≤ i) :
    (runOriginal137 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal137]
  exact DenseRoundtrip.dense_frame rows "vdiv" _ _ r i outside

#axiomsClean safeOriginal137
#axiomsClean frameOriginal137

def widthCandidate137 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_35_ptr : RegionName := "candidate_vmul_35"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  triton {
    r137_z = tl.arange($(rows))
    r137_value = (tl.load($(candidate_vmul_35_ptr) + ((((r137_z / $(32768)) % $(2)) * $(128)) + ((r137_z / $(256)) % $(128))), dtype=tl.float32) / 256.0)
    r137_value = r137_value.to(tl.float32)
    r137_value = tl.broadcast_to(r137_value, [$(rows)])
    tl.store($(candidate_vdiv_ptr) + r137_z, r137_value)
  }

theorem widthCandidate137_exact : widthCandidate137 65536=candidate137 := rfl

def runCandidate137 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate137 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate137,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate137 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 256≤b "candidate_vmul_35") (fit : rows≤65536) (out : rows≤b "candidate_vdiv") :
    Safety.traceSafeList (model rest) b (widthCandidate137 rows).surfaceBody s := by
  simp [widthCandidate137,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate137 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vdiv" ∨ rows ≤ i) :
    (runCandidate137 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate137]
  exact DenseRoundtrip.dense_frame rows "candidate_vdiv" _ _ r i outside

#axiomsClean safeCandidate137
#axiomsClean frameCandidate137

theorem values137 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<256 → s.mem "vmul_35" off=t.mem "candidate_vmul_35" off)
    (j : Fin rows) :
    (runOriginal137 rest rows s).val.mem "vdiv" j.val =
      (runCandidate137 rest rows t).val.mem "candidate_vdiv" j.val := by
  have inside := j.isLt
  simp only [runOriginal137,runCandidate137]
  rw [PointwiseScratch.dense_at rows "vdiv" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vdiv" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values137

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written137 : RegionPair := ⟨"vdiv","candidate_vdiv",65536⟩

attribute [local irreducible] runOriginal137 runCandidate137 in
theorem pairedAt137 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vmul_35 : 256 ≤ limits "vmul_35") (cap_candidate_vmul_35 : 256 ≤ limits "candidate_vmul_35") (cap_vdiv : 65536 ≤ limits "vdiv") (cap_candidate_vdiv : 65536 ≤ limits "candidate_vdiv") (same0 : ∀ off, off < 256 → s.mem "vmul_35" off = t.mem "candidate_vmul_35" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal137 rows).surfaceBody (widthCandidate137 rows).surfaceBody
      ⟨"vdiv","candidate_vdiv",rows⟩ s t a b := by
  have leftSafe := safeOriginal137 rest rows s limits cap_vmul_35 fit (fit.trans cap_vdiv)
  have rightSafe := safeCandidate137 rest rows t limits cap_candidate_vmul_35 fit (fit.trans cap_candidate_vdiv)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal137 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate137 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vdiv" i=b.mem "candidate_vdiv" i
    rw [ha,hb]
    exact values137 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal137 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate137 rest rows t r i outside

theorem pairedStage137 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_35 : 256 ≤ limits "vmul_35") (cap_candidate_vmul_35 : 256 ≤ limits "candidate_vmul_35") (cap_vdiv : 65536 ≤ limits "vdiv") (cap_candidate_vdiv : 65536 ≤ limits "candidate_vdiv") (same0 : ∀ off, off < 256 → s.mem "vmul_35" off = t.mem "candidate_vmul_35" off) :
    ∃ a b, StageResult (model rest) limits original137.surfaceBody candidate137.surfaceBody written137 s t a b := by
  simpa only [widthOriginal137_exact,widthCandidate137_exact,written137] using
    pairedAt137 rest limits s t 65536 (Nat.le_refl _) cap_vmul_35 cap_candidate_vmul_35 cap_vdiv cap_candidate_vdiv same0

#axiomsClean pairedAt137

#axiomsClean pairedStage137
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
