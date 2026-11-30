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

def widthOriginal110 (rows : Nat) : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vneg_ptr : RegionName := "vneg"
  triton {
    r110_z = tl.arange($(rows))
    r110_value = -tl.load($(vsum_1_ptr) + ((((r110_z / $(4096)) % $(2)) * $(8192)) + (((r110_z / $(32)) % $(128)) * $(64)) + (r110_z % $(32))), dtype=tl.bfloat16)
    r110_value = r110_value.to(tl.bfloat16)
    r110_value = tl.broadcast_to(r110_value, [$(rows)])
    tl.store($(vneg_ptr) + r110_z, r110_value)
  }

theorem widthOriginal110_exact : widthOriginal110 8192=original110 := rfl

def runOriginal110 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal110 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal110,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal110 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "vsum_1") (fit : rows≤8192) (out : rows≤b "vneg") :
    Safety.traceSafeList (model rest) b (widthOriginal110 rows).surfaceBody s := by
  simp [widthOriginal110,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal110 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vneg" ∨ rows ≤ i) :
    (runOriginal110 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal110]
  exact DenseRoundtrip.dense_frame rows "vneg" _ _ r i outside

#axiomsClean safeOriginal110
#axiomsClean frameOriginal110

def widthCandidate110 (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  triton {
    r110_z = tl.arange($(rows))
    r110_value = -tl.load($(candidate_vsum_1_ptr) + ((((r110_z / $(4096)) % $(2)) * $(8192)) + (((r110_z / $(32)) % $(128)) * $(64)) + (r110_z % $(32))), dtype=tl.bfloat16)
    r110_value = r110_value.to(tl.bfloat16)
    r110_value = tl.broadcast_to(r110_value, [$(rows)])
    tl.store($(candidate_vneg_ptr) + r110_z, r110_value)
  }

theorem widthCandidate110_exact : widthCandidate110 8192=candidate110 := rfl

def runCandidate110 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate110 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate110,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate110 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 16384≤b "candidate_vsum_1") (fit : rows≤8192) (out : rows≤b "candidate_vneg") :
    Safety.traceSafeList (model rest) b (widthCandidate110 rows).surfaceBody s := by
  simp [widthCandidate110,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate110 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vneg" ∨ rows ≤ i) :
    (runCandidate110 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate110]
  exact DenseRoundtrip.dense_frame rows "candidate_vneg" _ _ r i outside

#axiomsClean safeCandidate110
#axiomsClean frameCandidate110

theorem values110 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<16384 → s.mem "vsum_1" off=t.mem "candidate_vsum_1" off)
    (j : Fin rows) :
    (runOriginal110 rest rows s).val.mem "vneg" j.val =
      (runCandidate110 rest rows t).val.mem "candidate_vneg" j.val := by
  have inside := j.isLt
  simp only [runOriginal110,runCandidate110]
  rw [PointwiseScratch.dense_at rows "vneg" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vneg" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values110

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written110 : RegionPair := ⟨"vneg","candidate_vneg",8192⟩

attribute [local irreducible] runOriginal110 runCandidate110 in
theorem pairedAt110 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vsum_1 : 16384 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 16384 ≤ limits "candidate_vsum_1") (cap_vneg : 8192 ≤ limits "vneg") (cap_candidate_vneg : 8192 ≤ limits "candidate_vneg") (same0 : ∀ off, off < 16384 → s.mem "vsum_1" off = t.mem "candidate_vsum_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal110 rows).surfaceBody (widthCandidate110 rows).surfaceBody
      ⟨"vneg","candidate_vneg",rows⟩ s t a b := by
  have leftSafe := safeOriginal110 rest rows s limits cap_vsum_1 fit (fit.trans cap_vneg)
  have rightSafe := safeCandidate110 rest rows t limits cap_candidate_vsum_1 fit (fit.trans cap_candidate_vneg)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal110 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate110 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vneg" i=b.mem "candidate_vneg" i
    rw [ha,hb]
    exact values110 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal110 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate110 rest rows t r i outside

theorem pairedStage110 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_1 : 16384 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 16384 ≤ limits "candidate_vsum_1") (cap_vneg : 8192 ≤ limits "vneg") (cap_candidate_vneg : 8192 ≤ limits "candidate_vneg") (same0 : ∀ off, off < 16384 → s.mem "vsum_1" off = t.mem "candidate_vsum_1" off) :
    ∃ a b, StageResult (model rest) limits original110.surfaceBody candidate110.surfaceBody written110 s t a b := by
  simpa only [widthOriginal110_exact,widthCandidate110_exact,written110] using
    pairedAt110 rest limits s t 8192 (Nat.le_refl _) cap_vsum_1 cap_candidate_vsum_1 cap_vneg cap_candidate_vneg same0

#axiomsClean pairedAt110

#axiomsClean pairedStage110
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
