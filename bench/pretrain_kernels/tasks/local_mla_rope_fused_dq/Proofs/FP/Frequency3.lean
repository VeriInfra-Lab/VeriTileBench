import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixSource
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal3 (rows : Nat) : ComputeKernel :=
  let vpow_1_ptr : RegionName := "vpow_1"
  let vreciprocal_ptr : RegionName := "vreciprocal"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = 1.0 / tl.load($(vpow_1_ptr) + r3_z, dtype=tl.float32)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(vreciprocal_ptr) + r3_z, r3_value)
  }

theorem widthOriginal3_exact : widthOriginal3 4=original3 := rfl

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
    (lower0 : 4≤b "vpow_1") (fit : rows≤4) (out : rows≤b "vreciprocal") :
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
    (r : RegionName) (i : Nat) (outside : r≠"vreciprocal" ∨ rows ≤ i) :
    (runOriginal3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal3]
  exact DenseRoundtrip.dense_frame rows "vreciprocal" _ _ r i outside

#axiomsClean safeOriginal3
#axiomsClean frameOriginal3

def widthCandidate3 (rows : Nat) : ComputeKernel :=
  let candidate_vpow_1_ptr : RegionName := "candidate_vpow_1"
  let candidate_vreciprocal_ptr : RegionName := "candidate_vreciprocal"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = 1.0 / tl.load($(candidate_vpow_1_ptr) + r3_z, dtype=tl.float32)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(candidate_vreciprocal_ptr) + r3_z, r3_value)
  }

theorem widthCandidate3_exact : widthCandidate3 4=candidate3 := rfl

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
    (lower0 : 4≤b "candidate_vpow_1") (fit : rows≤4) (out : rows≤b "candidate_vreciprocal") :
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
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vreciprocal" ∨ rows ≤ i) :
    (runCandidate3 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate3]
  exact DenseRoundtrip.dense_frame rows "candidate_vreciprocal" _ _ r i outside

#axiomsClean safeCandidate3
#axiomsClean frameCandidate3


theorem balanced3 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤4) (same : ∀ off, off<4 → s.mem "vpow_1" off=t.mem "candidate_vpow_1" off) (j : Fin rows) :
    (runOriginal3 rest rows s).val.mem "vreciprocal" j.val =
      (runCandidate3 rest rows t).val.mem "candidate_vreciprocal" j.val := by
  simp only [runOriginal3,runCandidate3]
  rw [PointwiseScratch.dense_at rows "vreciprocal" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vreciprocal" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal3 runCandidate3 in
theorem paired3At (rest : Algebra Word) (rows : Nat) (fit : rows≤4)
    (b : RegionName→Nat) (s t : State Word) (srcA : 4≤b "vpow_1") (srcB : 4≤b "candidate_vpow_1")
    (dstA : rows≤b "vreciprocal") (dstB : rows≤b "candidate_vreciprocal") (same : ∀ off, off<4 → s.mem "vpow_1" off=t.mem "candidate_vpow_1" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal3 rows).surfaceBody
      (widthCandidate3 rows).surfaceBody ⟨"vreciprocal","candidate_vreciprocal",rows⟩ s t x y := by
  let a := runOriginal3 rest rows s
  let z := runCandidate3 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal3 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate3 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced3 rest rows s t fit same ⟨j,h⟩),
    frameOriginal3 rest rows s,frameCandidate3 rest rows t⟩

theorem paired3 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 4≤b "vpow_1") (srcB : 4≤b "candidate_vpow_1")
    (dstA : 4≤b "vreciprocal") (dstB : 4≤b "candidate_vreciprocal") (same : ∀ off, off<4 → s.mem "vpow_1" off=t.mem "candidate_vpow_1" off) :
    ∃ x y, StageResult (model rest) b original3.surfaceBody candidate3.surfaceBody
      ⟨"vreciprocal","candidate_vreciprocal",4⟩ s t x y := by
  rw [←widthOriginal3_exact,←widthCandidate3_exact]
  exact paired3At rest 4 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired3

end
end VeriTile.Triton.FP.MLARotary.Prefix
