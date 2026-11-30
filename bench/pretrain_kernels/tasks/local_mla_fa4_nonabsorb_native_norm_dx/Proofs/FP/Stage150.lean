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

def widthOriginal150 (rows : Nat) : ComputeKernel :=
  let vmul_39_ptr : RegionName := "vmul_39"
  let vsum_3_ptr : RegionName := "vsum_3"
  triton {
    r150_z = tl.arange($(rows))
    r150_lane = tl.arange($(256))
    r150_value = tl.sum(tl.load($(vmul_39_ptr) + ((((r150_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r150_z[:, None] % $(128)) * $(256)) + r150_lane[None, :]), dtype=tl.float32), axis=1)
    r150_value = r150_value.to(tl.float32)
    r150_value = tl.broadcast_to(r150_value, [$(rows)])
    tl.store($(vsum_3_ptr) + r150_z, r150_value)
  }

theorem widthOriginal150_exact : widthOriginal150 256=original150 := rfl

def runOriginal150 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal150 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal150,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal150 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "vmul_39") (fit : rows≤256) (out : rows≤b "vsum_3") :
    Safety.traceSafeList (model rest) b (widthOriginal150 rows).surfaceBody s := by
  simp [widthOriginal150,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal150 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vsum_3" ∨ rows ≤ i) :
    (runOriginal150 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal150]
  exact DenseRoundtrip.dense_frame rows "vsum_3" _ _ r i outside

#axiomsClean safeOriginal150
#axiomsClean frameOriginal150

def widthCandidate150 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_39_ptr : RegionName := "candidate_vmul_39"
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  triton {
    r150_z = tl.arange($(rows))
    r150_lane = tl.arange($(256))
    r150_value = tl.sum(tl.load($(candidate_vmul_39_ptr) + ((((r150_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r150_z[:, None] % $(128)) * $(256)) + r150_lane[None, :]), dtype=tl.float32), axis=1)
    r150_value = r150_value.to(tl.float32)
    r150_value = tl.broadcast_to(r150_value, [$(rows)])
    tl.store($(candidate_vsum_3_ptr) + r150_z, r150_value)
  }

theorem widthCandidate150_exact : widthCandidate150 256=candidate150 := rfl

def runCandidate150 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate150 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate150,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate150 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 65536≤b "candidate_vmul_39") (fit : rows≤256) (out : rows≤b "candidate_vsum_3") :
    Safety.traceSafeList (model rest) b (widthCandidate150 rows).surfaceBody s := by
  simp [widthCandidate150,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate150 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsum_3" ∨ rows ≤ i) :
    (runCandidate150 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate150]
  exact DenseRoundtrip.dense_frame rows "candidate_vsum_3" _ _ r i outside

#axiomsClean safeCandidate150
#axiomsClean frameCandidate150

theorem values150 (rest : Algebra Word) (rows : Nat) (s t : State Word)
    (fit : rows≤256)
    (same0 : ∀ off, off<65536 → s.mem "vmul_39" off=t.mem "candidate_vmul_39" off)
    (j : Fin rows) :
    (runOriginal150 rest rows s).val.mem "vsum_3" j.val =
      (runCandidate150 rest rows t).val.mem "candidate_vsum_3" j.val := by
  have inside := j.isLt
  simp only [runOriginal150,runCandidate150]
  rw [PointwiseScratch.dense_at rows "vsum_3" _ _ _ inside,
      PointwiseScratch.dense_at rows "candidate_vsum_3" _ _ _ inside]
  try dsimp only
  simp (disch := omega) only [same0]
  try rfl

#axiomsClean values150

end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written150 : RegionPair := ⟨"vsum_3","candidate_vsum_3",256⟩

attribute [local irreducible] runOriginal150 runCandidate150 in
theorem pairedAt150 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 256) (cap_vmul_39 : 65536 ≤ limits "vmul_39") (cap_candidate_vmul_39 : 65536 ≤ limits "candidate_vmul_39") (cap_vsum_3 : 256 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 256 ≤ limits "candidate_vsum_3") (same0 : ∀ off, off < 65536 → s.mem "vmul_39" off = t.mem "candidate_vmul_39" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal150 rows).surfaceBody (widthCandidate150 rows).surfaceBody
      ⟨"vsum_3","candidate_vsum_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal150 rest rows s limits cap_vmul_39 fit (fit.trans cap_vsum_3)
  have rightSafe := safeCandidate150 rest rows t limits cap_candidate_vmul_39 fit (fit.trans cap_candidate_vsum_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal150 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate150 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsum_3" i=b.mem "candidate_vsum_3" i
    rw [ha,hb]
    exact values150 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal150 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate150 rest rows t r i outside

theorem pairedStage150 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_39 : 65536 ≤ limits "vmul_39") (cap_candidate_vmul_39 : 65536 ≤ limits "candidate_vmul_39") (cap_vsum_3 : 256 ≤ limits "vsum_3") (cap_candidate_vsum_3 : 256 ≤ limits "candidate_vsum_3") (same0 : ∀ off, off < 65536 → s.mem "vmul_39" off = t.mem "candidate_vmul_39" off) :
    ∃ a b, StageResult (model rest) limits original150.surfaceBody candidate150.surfaceBody written150 s t a b := by
  simpa only [widthOriginal150_exact,widthCandidate150_exact,written150] using
    pairedAt150 rest limits s t 256 (Nat.le_refl _) cap_vmul_39 cap_candidate_vmul_39 cap_vsum_3 cap_candidate_vsum_3 same0

#axiomsClean pairedAt150

#axiomsClean pairedStage150
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
