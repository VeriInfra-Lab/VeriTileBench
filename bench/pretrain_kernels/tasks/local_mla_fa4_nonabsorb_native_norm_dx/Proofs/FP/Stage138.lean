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

def widthOriginal138 (rows : Nat) : ComputeKernel :=
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vpow_4_ptr : RegionName := "vpow_4"
  triton {
    r138_z = tl.arange($(rows))
    r138_value = ((tl.load($(vto_copy_18_ptr) + ((((r138_z / $(32768)) % $(2)) * $(32768)) + (((r138_z / $(256)) % $(128)) * $(256)) + (r138_z % $(256))), dtype=tl.float32)))
    r138_value = r138_value.to(tl.float32)
    r138_value = tl.broadcast_to(r138_value, [$(rows)])
    tl.store($(vpow_4_ptr) + r138_z, r138_value)
  }

theorem widthOriginal138_exact : widthOriginal138 65536=original138 := rfl

def runOriginal138 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal138 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal138,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal138 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vto_copy_18") (fit : rows≤65536) (out : rows≤b "vpow_4") :
    Safety.traceSafeList (model rest) b (widthOriginal138 rows).surfaceBody s := by
  simp [widthOriginal138,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal138 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vpow_4" ∨ rows ≤ i) :
    (runOriginal138 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal138]
  exact DenseRoundtrip.dense_frame rows "vpow_4" _ _ r i outside

#axiomsClean safeOriginal138
#axiomsClean frameOriginal138

def widthCandidate138 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vpow_4_ptr : RegionName := "candidate_vpow_4"
  triton {
    r138_z = tl.arange($(rows))
    r138_value = ((tl.load($(candidate_vto_copy_18_ptr) + ((((r138_z / $(32768)) % $(2)) * $(32768)) + (((r138_z / $(256)) % $(128)) * $(256)) + (r138_z % $(256))), dtype=tl.float32)))
    r138_value = r138_value.to(tl.float32)
    r138_value = tl.broadcast_to(r138_value, [$(rows)])
    tl.store($(candidate_vpow_4_ptr) + r138_z, r138_value)
  }

theorem widthCandidate138_exact : widthCandidate138 65536=candidate138 := rfl

def runCandidate138 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate138 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate138,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate138 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vto_copy_18") (fit : rows≤65536) (out : rows≤b "candidate_vpow_4") :
    Safety.traceSafeList (model rest) b (widthCandidate138 rows).surfaceBody s := by
  simp [widthCandidate138,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate138 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vpow_4" ∨ rows ≤ i) :
    (runCandidate138 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate138]
  exact DenseRoundtrip.dense_frame rows "candidate_vpow_4" _ _ r i outside

#axiomsClean safeCandidate138
#axiomsClean frameCandidate138

theorem values138 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤65536)
    (same0 : ∀ off, off<65536 → s.mem "vto_copy_18" off=t.mem "candidate_vto_copy_18" off)
    (j : Fin rows) :
    (runOriginal138 rest rows s).val.mem "vpow_4" j.val =
      (runCandidate138 rest rows t).val.mem "candidate_vpow_4" j.val := by
  have inside := j.isLt
  simp only [runOriginal138,runCandidate138]
  rw [PointwiseScratch.dense_at rows "vpow_4" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vpow_4" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values138

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written138 : RegionPair := ⟨"vpow_4","candidate_vpow_4",65536⟩

attribute [local irreducible] runOriginal138 runCandidate138 in
theorem pairedAt138 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 65536) (cap_vto_copy_18 : 65536 ≤ limits "vto_copy_18") (cap_candidate_vto_copy_18 : 65536 ≤ limits "candidate_vto_copy_18") (cap_vpow_4 : 65536 ≤ limits "vpow_4") (cap_candidate_vpow_4 : 65536 ≤ limits "candidate_vpow_4") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_18" off = t.mem "candidate_vto_copy_18" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal138 rows).surfaceBody (widthCandidate138 rows).surfaceBody
      ⟨"vpow_4","candidate_vpow_4",rows⟩ s t a b := by
  have leftSafe := safeOriginal138 rest rows s limits cap_vto_copy_18 fit (fit.trans cap_vpow_4)
  have rightSafe := safeCandidate138 rest rows t limits cap_candidate_vto_copy_18 fit (fit.trans cap_candidate_vpow_4)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal138 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate138 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vpow_4" i=b.mem "candidate_vpow_4" i
    rw [ha,hb]
    exact values138 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal138 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate138 rest rows t r i outside

theorem pairedStage138 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_18 : 65536 ≤ limits "vto_copy_18") (cap_candidate_vto_copy_18 : 65536 ≤ limits "candidate_vto_copy_18") (cap_vpow_4 : 65536 ≤ limits "vpow_4") (cap_candidate_vpow_4 : 65536 ≤ limits "candidate_vpow_4") (same0 : ∀ off, off < 65536 → s.mem "vto_copy_18" off = t.mem "candidate_vto_copy_18" off) :
    ∃ a b, StageResult (model rest) limits original138.surfaceBody candidate138.surfaceBody written138 s t a b := by
  simpa only [widthOriginal138_exact,widthCandidate138_exact,written138] using
    pairedAt138 rest limits s t 65536 (Nat.le_refl _) cap_vto_copy_18 cap_candidate_vto_copy_18 cap_vpow_4 cap_candidate_vpow_4 same0

#axiomsClean pairedAt138

#axiomsClean pairedStage138
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
