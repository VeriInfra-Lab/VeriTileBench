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

def widthOriginal3 (rows : Nat) : ComputeKernel :=
  let vmean_ptr : RegionName := "vmean"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = (tl.load($(vmean_ptr) + ((((r3_z / $(4096)) % $(2)) * $(4096)) + (r3_z % $(4096))), dtype=tl.float32) + 0.000001)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(vadd_ptr) + r3_z, r3_value)
  }

theorem widthOriginal3_exact : widthOriginal3 8192=original3 := rfl

def runOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "vmean") (fit : rows≤8192) (out : rows≤b "vadd") :
    Safety.traceSafeList (model rest) b (widthOriginal3 rows).surfaceBody s := by
  simp [widthOriginal3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vadd" ∨ rows ≤ i) :
    (runOriginal3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal3]
  exact DenseRoundtrip.dense_frame rows "vadd" _ _ r i outside

#axiomsClean safeOriginal3
#axiomsClean frameOriginal3

def widthCandidate3 (rows : Nat) : ComputeKernel :=
  let candidate_vmean_ptr : RegionName := "candidate_vmean"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = (tl.load($(candidate_vmean_ptr) + ((((r3_z / $(4096)) % $(2)) * $(4096)) + (r3_z % $(4096))), dtype=tl.float32) + 0.000001)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(candidate_vadd_ptr) + r3_z, r3_value)
  }

theorem widthCandidate3_exact : widthCandidate3 8192=candidate3 := rfl

def runCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 8192≤b "candidate_vmean") (fit : rows≤8192) (out : rows≤b "candidate_vadd") :
    Safety.traceSafeList (model rest) b (widthCandidate3 rows).surfaceBody s := by
  simp [widthCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate3 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vadd" ∨ rows ≤ i) :
    (runCandidate3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate3]
  exact DenseRoundtrip.dense_frame rows "candidate_vadd" _ _ r i outside

#axiomsClean safeCandidate3
#axiomsClean frameCandidate3

theorem values3 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤8192)
    (same0 : ∀ off, off<8192 → s.mem "vmean" off=t.mem "candidate_vmean" off)
    (j : Fin rows) :
    (runOriginal3 rest rows s).val.mem "vadd" j.val =
      (runCandidate3 rest rows t).val.mem "candidate_vadd" j.val := by
  have inside := j.isLt
  simp only [runOriginal3,runCandidate3]
  rw [PointwiseScratch.dense_at rows "vadd" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vadd" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values3

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written3 : RegionPair := ⟨"vadd","candidate_vadd",8192⟩

attribute [local irreducible] runOriginal3 runCandidate3 in
theorem pairedAt3 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 8192) (cap_vmean : 8192 ≤ limits "vmean") (cap_candidate_vmean : 8192 ≤ limits "candidate_vmean") (cap_vadd : 8192 ≤ limits "vadd") (cap_candidate_vadd : 8192 ≤ limits "candidate_vadd") (same0 : ∀ off, off < 8192 → s.mem "vmean" off = t.mem "candidate_vmean" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal3 rows).surfaceBody (widthCandidate3 rows).surfaceBody
      ⟨"vadd","candidate_vadd",rows⟩ s t a b := by
  have leftSafe := safeOriginal3 rest rows s limits cap_vmean fit (fit.trans cap_vadd)
  have rightSafe := safeCandidate3 rest rows t limits cap_candidate_vmean fit (fit.trans cap_candidate_vadd)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal3 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate3 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd" i=b.mem "candidate_vadd" i
    rw [ha,hb]
    exact values3 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal3 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate3 rest rows t r i outside

theorem pairedStage3 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmean : 8192 ≤ limits "vmean") (cap_candidate_vmean : 8192 ≤ limits "candidate_vmean") (cap_vadd : 8192 ≤ limits "vadd") (cap_candidate_vadd : 8192 ≤ limits "candidate_vadd") (same0 : ∀ off, off < 8192 → s.mem "vmean" off = t.mem "candidate_vmean" off) :
    ∃ a b, StageResult (model rest) limits original3.surfaceBody candidate3.surfaceBody written3 s t a b := by
  simpa only [widthOriginal3_exact,widthCandidate3_exact,written3] using
    pairedAt3 rest limits s t 8192 (Nat.le_refl _) cap_vmean cap_candidate_vmean cap_vadd cap_candidate_vadd same0

#axiomsClean pairedAt3

#axiomsClean pairedStage3
end
end VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd
