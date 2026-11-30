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

def widthOriginal140 (rows : Nat) : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vmul_36_ptr : RegionName := "vmul_36"
  let vmul_37_ptr : RegionName := "vmul_37"
  triton {
    r140_z = tl.arange($(rows))
    r140_value = (tl.load($(vdiv_ptr) + ((((r140_z / $(32768)) % $(2)) * $(32768)) + (((r140_z / $(256)) % $(128)) * $(256)) + (r140_z % $(256))), dtype=tl.float32) * tl.load($(vmul_36_ptr) + ((((r140_z / $(32768)) % $(2)) * $(32768)) + (((r140_z / $(256)) % $(128)) * $(256)) + (r140_z % $(256))), dtype=tl.float32))
    r140_value = r140_value.to(tl.float32)
    r140_value = tl.broadcast_to(r140_value, [$(rows)])
    tl.store($(vmul_37_ptr) + r140_z, r140_value)
  }

theorem widthOriginal140_exact : widthOriginal140 65536=original140 := rfl

def runOriginal140 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal140 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal140,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal140 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vdiv") (lower1 : 65536≤b "vmul_36") (fit : rows≤65536) (out : rows≤b "vmul_37") :
    Safety.traceSafeList (model rest) b (widthOriginal140 rows).surfaceBody s := by
  simp [widthOriginal140,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal140 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vmul_37" ∨ rows ≤ i) :
    (runOriginal140 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal140]
  exact DenseRoundtrip.dense_frame rows "vmul_37" _ _ r i outside

#axiomsClean safeOriginal140
#axiomsClean frameOriginal140

def widthCandidate140 (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vmul_36_ptr : RegionName := "candidate_vmul_36"
  let candidate_vmul_37_ptr : RegionName := "candidate_vmul_37"
  triton {
    r140_z = tl.arange($(rows))
    r140_value = (tl.load($(candidate_vdiv_ptr) + ((((r140_z / $(32768)) % $(2)) * $(32768)) + (((r140_z / $(256)) % $(128)) * $(256)) + (r140_z % $(256))), dtype=tl.float32) * tl.load($(candidate_vmul_36_ptr) + ((((r140_z / $(32768)) % $(2)) * $(32768)) + (((r140_z / $(256)) % $(128)) * $(256)) + (r140_z % $(256))), dtype=tl.float32))
    r140_value = r140_value.to(tl.float32)
    r140_value = tl.broadcast_to(r140_value, [$(rows)])
    tl.store($(candidate_vmul_37_ptr) + r140_z, r140_value)
  }

theorem widthCandidate140_exact : widthCandidate140 65536=candidate140 := rfl

def runCandidate140 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate140 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate140,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate140 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vdiv") (lower1 : 65536≤b "candidate_vmul_36") (fit : rows≤65536) (out : rows≤b "candidate_vmul_37") :
    Safety.traceSafeList (model rest) b (widthCandidate140 rows).surfaceBody s := by
  simp [widthCandidate140,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate140 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_37" ∨ rows ≤ i) :
    (runCandidate140 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate140]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_37" _ _ r i outside

#axiomsClean safeCandidate140
#axiomsClean frameCandidate140

theorem values140 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vdiv" off=t.mem "candidate_vdiv" off) (same1 : ∀ off, off<65536 → s.mem "vmul_36" off=t.mem "candidate_vmul_36" off)
    (j : Fin rows) :
    (runOriginal140 rest rows s).val.mem "vmul_37" j.val =
      (runCandidate140 rest rows t).val.mem "candidate_vmul_37" j.val := by
  have inside := j.isLt
  simp only [runOriginal140,runCandidate140]
  rw [PointwiseScratch.dense_at rows "vmul_37" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vmul_37" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0,same1]
  try rfl

#axiomsClean values140

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written140 : RegionPair := ⟨"vmul_37","candidate_vmul_37",65536⟩

attribute [local irreducible] runOriginal140 runCandidate140 in
theorem pairedAt140 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vdiv : 65536 ≤ limits "vdiv") (cap_vmul_36 : 65536 ≤ limits "vmul_36") (cap_candidate_vdiv : 65536 ≤ limits "candidate_vdiv") (cap_candidate_vmul_36 : 65536 ≤ limits "candidate_vmul_36") (cap_vmul_37 : 65536 ≤ limits "vmul_37") (cap_candidate_vmul_37 : 65536 ≤ limits "candidate_vmul_37") (same0 : ∀ off, off < 65536 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_36" off = t.mem "candidate_vmul_36" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal140 rows).surfaceBody (widthCandidate140 rows).surfaceBody
      ⟨"vmul_37","candidate_vmul_37",rows⟩ s t a b := by
  have leftSafe := safeOriginal140 rest rows s limits cap_vdiv cap_vmul_36 fit (fit.trans cap_vmul_37)
  have rightSafe := safeCandidate140 rest rows t limits cap_candidate_vdiv cap_candidate_vmul_36 fit (fit.trans cap_candidate_vmul_37)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal140 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate140 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_37" i=b.mem "candidate_vmul_37" i
    rw [ha,hb]
    exact values140 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal140 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate140 rest rows t r i outside

theorem pairedStage140 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vdiv : 65536 ≤ limits "vdiv") (cap_vmul_36 : 65536 ≤ limits "vmul_36") (cap_candidate_vdiv : 65536 ≤ limits "candidate_vdiv") (cap_candidate_vmul_36 : 65536 ≤ limits "candidate_vmul_36") (cap_vmul_37 : 65536 ≤ limits "vmul_37") (cap_candidate_vmul_37 : 65536 ≤ limits "candidate_vmul_37") (same0 : ∀ off, off < 65536 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) (same1 : ∀ off, off < 65536 → s.mem "vmul_36" off = t.mem "candidate_vmul_36" off) :
    ∃ a b, StageResult (model rest) limits original140.surfaceBody candidate140.surfaceBody written140 s t a b := by
  simpa only [widthOriginal140_exact,widthCandidate140_exact,written140] using
    pairedAt140 rest limits s t 65536 (Nat.le_refl _) cap_vdiv cap_vmul_36 cap_candidate_vdiv cap_candidate_vmul_36 cap_vmul_37 cap_candidate_vmul_37 same0 same1

#axiomsClean pairedAt140

#axiomsClean pairedStage140
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
