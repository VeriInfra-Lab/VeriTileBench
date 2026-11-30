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

def widthOriginal1 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vdiv_ptr : RegionName := "vdiv"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = (tl.load($(vto_copy_ptr) + r1_z, dtype=tl.float32) / 8.0)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(vdiv_ptr) + r1_z, r1_value)
  }

theorem widthOriginal1_exact : widthOriginal1 4=original1 := rfl

def runOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 4≤b "vto_copy") (fit : rows≤4) (out : rows≤b "vdiv") :
    Safety.traceSafeList (model rest) b (widthOriginal1 rows).surfaceBody s := by
  simp [widthOriginal1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameOriginal1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vdiv" ∨ rows ≤ i) :
    (runOriginal1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal1]
  exact DenseRoundtrip.dense_frame rows "vdiv" _ _ r i outside

#axiomsClean safeOriginal1
#axiomsClean frameOriginal1

def widthCandidate1 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  triton {
    r1_z = tl.arange($(rows))
    r1_value = (tl.load($(candidate_vto_copy_ptr) + r1_z, dtype=tl.float32) / 8.0)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(rows)])
    tl.store($(candidate_vdiv_ptr) + r1_z, r1_value)
  }

theorem widthCandidate1_exact : widthCandidate1 4=candidate1 := rfl

def runCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 4≤b "candidate_vto_copy") (fit : rows≤4) (out : rows≤b "candidate_vdiv") :
    Safety.traceSafeList (model rest) b (widthCandidate1 rows).surfaceBody s := by
  simp [widthCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate1 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vdiv" ∨ rows ≤ i) :
    (runCandidate1 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate1]
  exact DenseRoundtrip.dense_frame rows "candidate_vdiv" _ _ r i outside

#axiomsClean safeCandidate1
#axiomsClean frameCandidate1


theorem balanced1 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤4) (same : ∀ off, off<4 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off) (j : Fin rows) :
    (runOriginal1 rest rows s).val.mem "vdiv" j.val =
      (runCandidate1 rest rows t).val.mem "candidate_vdiv" j.val := by
  simp only [runOriginal1,runCandidate1]
  rw [PointwiseScratch.dense_at rows "vdiv" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vdiv" _ _ _ j.isLt]
  try dsimp only
  simp (disch := omega) only [same]
  try rfl

attribute [local irreducible] runOriginal1 runCandidate1 in
theorem paired1At (rest : Algebra Word) (rows : Nat) (fit : rows≤4)
    (b : RegionName→Nat) (s t : State Word) (srcA : 4≤b "vto_copy") (srcB : 4≤b "candidate_vto_copy")
    (dstA : rows≤b "vdiv") (dstB : rows≤b "candidate_vdiv") (same : ∀ off, off<4 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off) :
    ∃ x y, StageResult (model rest) b (widthOriginal1 rows).surfaceBody
      (widthCandidate1 rows).surfaceBody ⟨"vdiv","candidate_vdiv",rows⟩ s t x y := by
  let a := runOriginal1 rest rows s
  let z := runCandidate1 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal1 rest rows s b srcA fit dstA⟩,
    ⟨z.property,safeCandidate1 rest rows t b srcB fit dstB⟩,
    (fun j h=>balanced1 rest rows s t fit same ⟨j,h⟩),
    frameOriginal1 rest rows s,frameCandidate1 rest rows t⟩

theorem paired1 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) (srcA : 4≤b "vto_copy") (srcB : 4≤b "candidate_vto_copy")
    (dstA : 4≤b "vdiv") (dstB : 4≤b "candidate_vdiv") (same : ∀ off, off<4 → s.mem "vto_copy" off=t.mem "candidate_vto_copy" off) :
    ∃ x y, StageResult (model rest) b original1.surfaceBody candidate1.surfaceBody
      ⟨"vdiv","candidate_vdiv",4⟩ s t x y := by
  rw [←widthOriginal1_exact,←widthCandidate1_exact]
  exact paired1At rest 4 (Nat.le_refl _) b s t srcA srcB dstA dstB same

#axiomsClean paired1

end
end VeriTile.Triton.FP.MLARotary.Prefix
