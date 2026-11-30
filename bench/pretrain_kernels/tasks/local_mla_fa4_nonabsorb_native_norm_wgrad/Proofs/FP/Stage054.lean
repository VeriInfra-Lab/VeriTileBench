import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal54 (rows : Nat) : ComputeKernel :=
  let vcat_3_ptr : RegionName := "vcat_3"
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  triton {
    r54_z = tl.arange($(rows))
    r54_value = tl.load($(vcat_3_ptr) + ((((r54_z / $(192)) % $(128)) * $(1536)) + (((r54_z / $(24576)) % $(8)) * $(192)) + (r54_z % $(192))), dtype=tl.bfloat16)
    r54_value = r54_value.to(tl.float32)
    r54_value = tl.broadcast_to(r54_value, [$(rows)])
    tl.store($(vto_copy_22_ptr) + r54_z, r54_value)
  }

theorem widthOriginal54_exact : widthOriginal54 196608=original54 := rfl

def runOriginal54 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal54 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal54 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "vcat_3") (fit : rows≤196608) (out : rows≤b "vto_copy_22") :
    Safety.traceSafeList (model rest) b (widthOriginal54 rows).surfaceBody s := by
  simp [widthOriginal54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal54 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_22" ∨ rows ≤ i) :
    (runOriginal54 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal54]
  exact DenseRoundtrip.dense_frame rows "vto_copy_22" _ _ r i outside

#axiomsClean safeOriginal54
#axiomsClean frameOriginal54

def widthCandidate54 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  triton {
    r54_z = tl.arange($(rows))
    r54_value = tl.load($(candidate_vcat_3_ptr) + ((((r54_z / $(192)) % $(128)) * $(1536)) + (((r54_z / $(24576)) % $(8)) * $(192)) + (r54_z % $(192))), dtype=tl.bfloat16)
    r54_value = r54_value.to(tl.float32)
    r54_value = tl.broadcast_to(r54_value, [$(rows)])
    tl.store($(candidate_vto_copy_22_ptr) + r54_z, r54_value)
  }

theorem widthCandidate54_exact : widthCandidate54 196608=candidate54 := rfl

def runCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate54 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 393216≤b "candidate_vcat_3") (fit : rows≤196608) (out : rows≤b "candidate_vto_copy_22") :
    Safety.traceSafeList (model rest) b (widthCandidate54 rows).surfaceBody s := by
  simp [widthCandidate54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate54 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_22" ∨ rows ≤ i) :
    (runCandidate54 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate54]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_22" _ _ r i outside

#axiomsClean safeCandidate54
#axiomsClean frameCandidate54

theorem values54 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤196608)
    (same0 : ∀ off, off<393216 → s.mem "vcat_3" off=t.mem "candidate_vcat_3" off)
    (j : Fin rows) :
    (runOriginal54 rest rows s).val.mem "vto_copy_22" j.val =
      (runCandidate54 rest rows t).val.mem "candidate_vto_copy_22" j.val := by
  have inside := j.isLt
  simp only [runOriginal54,runCandidate54]
  rw [PointwiseScratch.dense_at rows "vto_copy_22" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vto_copy_22" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values54

end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written54 : RegionPair := ⟨"vto_copy_22","candidate_vto_copy_22",196608⟩

attribute [local irreducible] runOriginal54 runCandidate54 in
theorem pairedAt54 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 196608) (cap_vcat_3 : 393216 ≤ limits "vcat_3") (cap_candidate_vcat_3 : 393216 ≤ limits "candidate_vcat_3") (cap_vto_copy_22 : 196608 ≤ limits "vto_copy_22") (cap_candidate_vto_copy_22 : 196608 ≤ limits "candidate_vto_copy_22") (same0 : ∀ off, off < 393216 → s.mem "vcat_3" off = t.mem "candidate_vcat_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal54 rows).surfaceBody (widthCandidate54 rows).surfaceBody
      ⟨"vto_copy_22","candidate_vto_copy_22",rows⟩ s t a b := by
  have leftSafe := safeOriginal54 rest rows s limits cap_vcat_3 fit (fit.trans cap_vto_copy_22)
  have rightSafe := safeCandidate54 rest rows t limits cap_candidate_vcat_3 fit (fit.trans cap_candidate_vto_copy_22)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal54 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate54 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_22" i=b.mem "candidate_vto_copy_22" i
    rw [ha,hb]
    exact values54 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal54 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate54 rest rows t r i outside

theorem pairedStage54 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vcat_3 : 393216 ≤ limits "vcat_3") (cap_candidate_vcat_3 : 393216 ≤ limits "candidate_vcat_3") (cap_vto_copy_22 : 196608 ≤ limits "vto_copy_22") (cap_candidate_vto_copy_22 : 196608 ≤ limits "candidate_vto_copy_22") (same0 : ∀ off, off < 393216 → s.mem "vcat_3" off = t.mem "candidate_vcat_3" off) :
    ∃ a b, StageResult (model rest) limits original54.surfaceBody candidate54.surfaceBody written54 s t a b := by
  simpa only [widthOriginal54_exact,widthCandidate54_exact,written54] using
    pairedAt54 rest limits s t 196608 (Nat.le_refl _) cap_vcat_3 cap_candidate_vcat_3 cap_vto_copy_22 cap_candidate_vto_copy_22 same0

#axiomsClean pairedAt54

#axiomsClean pairedStage54
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
