import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal4 (rows : Nat) : ComputeKernel :=
  let vadd_ptr : RegionName := "vadd"
  let vrsqrt_ptr : RegionName := "vrsqrt"
  triton {
    r4_z = tl.arange($(rows))
    r4_value = tl.rsqrt(tl.load($(vadd_ptr) + ((((r4_z / $(4096)) % $(2)) * $(4096)) + (r4_z % $(4096))), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(rows)])
    tl.store($(vrsqrt_ptr) + r4_z, r4_value)
  }

theorem widthOriginal4_exact : widthOriginal4 8192=original4 := rfl

def runOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal4 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vadd") (fit : rows≤8192) (out : rows≤b "vrsqrt") :
    Safety.traceSafeList (model rest) b (widthOriginal4 rows).surfaceBody s := by
  simp [widthOriginal4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal4 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vrsqrt" ∨ rows ≤ i) :
    (runOriginal4 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal4]
  exact DenseRoundtrip.dense_frame rows "vrsqrt" _ _ r i outside

#axiomsClean safeOriginal4
#axiomsClean frameOriginal4

def widthCandidate4 (rows : Nat) : ComputeKernel :=
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  triton {
    r4_z = tl.arange($(rows))
    r4_value = tl.rsqrt(tl.load($(candidate_vadd_ptr) + ((((r4_z / $(4096)) % $(2)) * $(4096)) + (r4_z % $(4096))), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(rows)])
    tl.store($(candidate_vrsqrt_ptr) + r4_z, r4_value)
  }

theorem widthCandidate4_exact : widthCandidate4 8192=candidate4 := rfl

def runCandidate4 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate4 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate4 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vadd") (fit : rows≤8192) (out : rows≤b "candidate_vrsqrt") :
    Safety.traceSafeList (model rest) b (widthCandidate4 rows).surfaceBody s := by
  simp [widthCandidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate4 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vrsqrt" ∨ rows ≤ i) :
    (runCandidate4 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate4]
  exact DenseRoundtrip.dense_frame rows "candidate_vrsqrt" _ _ r i outside

#axiomsClean safeCandidate4
#axiomsClean frameCandidate4

theorem values4 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<8192 → s.mem "vadd" off=t.mem "candidate_vadd" off)
    (j : Fin rows) :
    (runOriginal4 rest rows s).val.mem "vrsqrt" j.val =
      (runCandidate4 rest rows t).val.mem "candidate_vrsqrt" j.val := by
  have inside := j.isLt
  simp only [runOriginal4,runCandidate4]
  rw [PointwiseScratch.dense_at rows "vrsqrt" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vrsqrt" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values4

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written4 : RegionPair := ⟨"vrsqrt","candidate_vrsqrt",8192⟩

attribute [local irreducible] runOriginal4 runCandidate4 in
theorem pairedAt4 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vadd : 8192 ≤ limits "vadd") (cap_candidate_vadd : 8192 ≤ limits "candidate_vadd") (cap_vrsqrt : 8192 ≤ limits "vrsqrt") (cap_candidate_vrsqrt : 8192 ≤ limits "candidate_vrsqrt") (same0 : ∀ off, off < 8192 → s.mem "vadd" off = t.mem "candidate_vadd" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal4 rows).surfaceBody (widthCandidate4 rows).surfaceBody
      ⟨"vrsqrt","candidate_vrsqrt",rows⟩ s t a b := by
  have leftSafe := safeOriginal4 rest rows s limits cap_vadd fit (fit.trans cap_vrsqrt)
  have rightSafe := safeCandidate4 rest rows t limits cap_candidate_vadd fit (fit.trans cap_candidate_vrsqrt)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal4 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate4 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vrsqrt" i=b.mem "candidate_vrsqrt" i
    rw [ha,hb]
    exact values4 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal4 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate4 rest rows t r i outside

theorem pairedStage4 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd : 8192 ≤ limits "vadd") (cap_candidate_vadd : 8192 ≤ limits "candidate_vadd") (cap_vrsqrt : 8192 ≤ limits "vrsqrt") (cap_candidate_vrsqrt : 8192 ≤ limits "candidate_vrsqrt") (same0 : ∀ off, off < 8192 → s.mem "vadd" off = t.mem "candidate_vadd" off) :
    ∃ a b, StageResult (model rest) limits original4.surfaceBody candidate4.surfaceBody written4 s t a b := by
  simpa only [widthOriginal4_exact,widthCandidate4_exact,written4] using
    pairedAt4 rest limits s t 8192 (Nat.le_refl _) cap_vadd cap_candidate_vadd cap_vrsqrt cap_candidate_vrsqrt same0

#axiomsClean pairedAt4

#axiomsClean pairedStage4
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd
