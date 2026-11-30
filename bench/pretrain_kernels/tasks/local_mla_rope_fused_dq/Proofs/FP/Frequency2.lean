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

def widthOriginal2 (rows : Nat) : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vpow_1_ptr : RegionName := "vpow_1"
  triton {
    r2_z = tl.arange($(rows))
    r2_value = tl.extra.cuda.libdevice.pow($(10000), tl.load($(vdiv_ptr) + r2_z, dtype=tl.float32))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(vpow_1_ptr) + r2_z, r2_value)
  }

theorem widthOriginal2_exact : widthOriginal2 4=original2 := rfl

def runOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal2 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 4≤b "vdiv") (fit : rows≤4) (out : rows≤b "vpow_1") :
    Safety.traceSafeList (model rest) b (widthOriginal2 rows).surfaceBody s := by
  simp [widthOriginal2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal2 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vpow_1" ∨ rows ≤ i) :
    (runOriginal2 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal2]
  exact DenseRoundtrip.dense_frame rows "vpow_1" _ _ r i outside

#axiomsClean safeOriginal2
#axiomsClean frameOriginal2

def widthCandidate2 (rows : Nat) : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vpow_1_ptr : RegionName := "candidate_vpow_1"
  triton {
    r2_z = tl.arange($(rows))
    r2_value = tl.extra.cuda.libdevice.pow($(10000), tl.load($(candidate_vdiv_ptr) + r2_z, dtype=tl.float32))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(candidate_vpow_1_ptr) + r2_z, r2_value)
  }

theorem widthCandidate2_exact : widthCandidate2 4=candidate2 := rfl

def runCandidate2 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate2 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate2 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 4≤b "candidate_vdiv") (fit : rows≤4) (out : rows≤b "candidate_vpow_1") :
    Safety.traceSafeList (model rest) b (widthCandidate2 rows).surfaceBody s := by
  simp [widthCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate2 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vpow_1" ∨ rows ≤ i) :
    (runCandidate2 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate2]
  exact DenseRoundtrip.dense_frame rows "candidate_vpow_1" _ _ r i outside

#axiomsClean safeCandidate2
#axiomsClean frameCandidate2


theorem balanced2 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤4) (same : ∀ off, off<4 → s.mem "vdiv" off=t.mem "candidate_vdiv" off) (j : Fin rows) :
    (runOriginal2 rest rows s).val.mem "vpow_1" j.val =
      (runCandidate2 rest rows t).val.mem "candidate_vpow_1" j.val := by
  simp only [runOriginal2,runCandidate2]
  rw [PointwiseScratch.dense_at rows "vpow_1" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vpow_1" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal2 runCandidate2 in
theorem paired2At (rest : Algebra Word) (rows : Nat) (fit : rows≤4)
    (b : RegionName→Nat) (s t : State Word) (srcA : 4≤b "vdiv") (srcB : 4≤b "candidate_vdiv")
    (dstA : rows≤b "vpow_1") (dstB : rows≤b "candidate_vpow_1") (same : ∀ off, off<4 → s.mem "vdiv" off=t.mem "candidate_vdiv" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal2 rows).surfaceBody
      (widthCandidate2 rows).surfaceBody ⟨"vpow_1","candidate_vpow_1",rows⟩ s t x y := by
  let a := runOriginal2 rest rows s
  let z := runCandidate2 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal2 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate2 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced2 rest rows s t fit same ⟨j,h⟩),
    frameOriginal2 rest rows s,frameCandidate2 rest rows t⟩

theorem paired2 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 4≤b "vdiv") (srcB : 4≤b "candidate_vdiv")
    (dstA : 4≤b "vpow_1") (dstB : 4≤b "candidate_vpow_1") (same : ∀ off, off<4 → s.mem "vdiv" off=t.mem "candidate_vdiv" off) :
    ∃ x y, StageResult (model rest) b original2.surfaceBody candidate2.surfaceBody
      ⟨"vpow_1","candidate_vpow_1",4⟩ s t x y := by
  rw [←widthOriginal2_exact,←widthCandidate2_exact]
  exact paired2At rest 4 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired2

end
end VeriTile.Triton.FP.MLARotary.Prefix
