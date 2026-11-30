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

def widthOriginal155 (rows : Nat) : ComputeKernel :=
  let vto_copy_16_ptr : RegionName := "vto_copy_16"
  let vpow_6_ptr : RegionName := "vpow_6"
  triton {
    r155_z = tl.arange($(rows))
    r155_value = ((tl.load($(vto_copy_16_ptr) + ((((r155_z / $(32768)) % $(2)) * $(32768)) + (((r155_z / $(256)) % $(128)) * $(256)) + (r155_z % $(256))), dtype=tl.float32)))
    r155_value = r155_value.to(tl.float32)
    r155_value = tl.broadcast_to(r155_value, [$(rows)])
    tl.store($(vpow_6_ptr) + r155_z, r155_value)
  }

theorem widthOriginal155_exact : widthOriginal155 65536=original155 := rfl

def runOriginal155 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal155 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal155,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal155 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vto_copy_16") (fit : rows≤65536) (out : rows≤b "vpow_6") :
    Safety.traceSafeList (model rest) b (widthOriginal155 rows).surfaceBody s := by
  simp [widthOriginal155,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal155 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vpow_6" ∨ rows ≤ i) :
    (runOriginal155 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal155]
  exact DenseRoundtrip.dense_frame rows "vpow_6" _ _ r i outside

#axiomsClean safeOriginal155
#axiomsClean frameOriginal155

def widthCandidate155 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_16_ptr : RegionName := "candidate_vto_copy_16"
  let candidate_vpow_6_ptr : RegionName := "candidate_vpow_6"
  triton {
    r155_z = tl.arange($(rows))
    r155_value = ((tl.load($(candidate_vto_copy_16_ptr) + ((((r155_z / $(32768)) % $(2)) * $(32768)) + (((r155_z / $(256)) % $(128)) * $(256)) + (r155_z % $(256))), dtype=tl.float32)))
    r155_value = r155_value.to(tl.float32)
    r155_value = tl.broadcast_to(r155_value, [$(rows)])
    tl.store($(candidate_vpow_6_ptr) + r155_z, r155_value)
  }

theorem widthCandidate155_exact : widthCandidate155 65536=candidate155 := rfl

def runCandidate155 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate155 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate155,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate155 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vto_copy_16") (fit : rows≤65536) (out : rows≤b "candidate_vpow_6") :
    Safety.traceSafeList (model rest) b (widthCandidate155 rows).surfaceBody s := by
  simp [widthCandidate155,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate155 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vpow_6" ∨ rows ≤ i) :
    (runCandidate155 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate155]
  exact DenseRoundtrip.dense_frame rows "candidate_vpow_6" _ _ r i outside

#axiomsClean safeCandidate155
#axiomsClean frameCandidate155

theorem values155 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_16" off=t.mem "candidate_vto_copy_16" off)
    (j : Fin rows) :
    (runOriginal155 rest rows s).val.mem "vpow_6" j.val =
      (runCandidate155 rest rows t).val.mem "candidate_vpow_6" j.val := by
  have inside := j.isLt
  simp only [runOriginal155,runCandidate155]
  rw [PointwiseScratch.dense_at rows "vpow_6" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vpow_6" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values155

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written155 : RegionPair := ⟨"vpow_6","candidate_vpow_6",65536⟩

attribute [local irreducible] runOriginal155 runCandidate155 in
theorem pairedAt155 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_16 : 65536 ≤ limits "vto_copy_16") (cap_candidate_vto_copy_16 : 65536 ≤ limits "candidate_vto_copy_16") (cap_vpow_6 : 65536 ≤ limits "vpow_6") (cap_candidate_vpow_6 : 65536 ≤ limits "candidate_vpow_6") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_16" off = t.mem "candidate_vto_copy_16" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal155 rows).surfaceBody (widthCandidate155 rows).surfaceBody
      ⟨"vpow_6","candidate_vpow_6",rows⟩ s t a b := by
  have leftSafe := safeOriginal155 rest rows s limits cap_vto_copy_16 fit (fit.trans cap_vpow_6)
  have rightSafe := safeCandidate155 rest rows t limits cap_candidate_vto_copy_16 fit (fit.trans cap_candidate_vpow_6)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal155 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate155 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vpow_6" i=b.mem "candidate_vpow_6" i
    rw [ha,hb]
    exact values155 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal155 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate155 rest rows t r i outside

theorem pairedStage155 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_16 : 65536 ≤ limits "vto_copy_16") (cap_candidate_vto_copy_16 : 65536 ≤ limits "candidate_vto_copy_16") (cap_vpow_6 : 65536 ≤ limits "vpow_6") (cap_candidate_vpow_6 : 65536 ≤ limits "candidate_vpow_6") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_16" off = t.mem "candidate_vto_copy_16" off) :
    ∃ a b, StageResult (model rest) limits original155.surfaceBody candidate155.surfaceBody written155 s t a b := by
  simpa only [widthOriginal155_exact,widthCandidate155_exact,written155] using
    pairedAt155 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_16 cap_candidate_vto_copy_16 cap_vpow_6 cap_candidate_vpow_6 same0

#axiomsClean pairedAt155

#axiomsClean pairedStage155
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
