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

def widthOriginal0 (rows : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.toReal((tl.cast(r0_z, tl.int64) * tl.full([], $(2), dtype=tl.int64)))
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(vto_copy_ptr) + r0_z, r0_value)
  }

theorem widthOriginal0_exact : widthOriginal0 4=original0 := rfl

def runOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (out : rows≤b "vto_copy") :
    Safety.traceSafeList (model rest) b (widthOriginal0 rows).surfaceBody s := by
  simp [widthOriginal0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  intro j
  exact j.isLt.trans_le out


theorem frameOriginal0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy" ∨ rows ≤ i) :
    (runOriginal0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal0]
  exact DenseRoundtrip.dense_frame rows "vto_copy" _ _ r i outside

#axiomsClean safeOriginal0
#axiomsClean frameOriginal0

def widthCandidate0 (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.toReal((tl.cast(r0_z, tl.int64) * tl.full([], $(2), dtype=tl.int64)))
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(candidate_vto_copy_ptr) + r0_z, r0_value)
  }

theorem widthCandidate0_exact : widthCandidate0 4=candidate0 := rfl

def runCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (out : rows≤b "candidate_vto_copy") :
    Safety.traceSafeList (model rest) b (widthCandidate0 rows).surfaceBody s := by
  simp [widthCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  intro j
  exact j.isLt.trans_le out


theorem frameCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy" ∨ rows ≤ i) :
    (runCandidate0 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate0]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy" _ _ r i outside

#axiomsClean safeCandidate0
#axiomsClean frameCandidate0


theorem balanced0 (rest : Algebra Word) (rows : Nat)
    (s t : State Word) (fit : rows≤4)  (j : Fin rows) :
    (runOriginal0 rest rows s).val.mem "vto_copy" j.val =
      (runCandidate0 rest rows t).val.mem "candidate_vto_copy" j.val := by
  simp only [runOriginal0,runCandidate0]
  rw [PointwiseScratch.dense_at rows "vto_copy" _ _ _ j.isLt,
      PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ _ j.isLt]
  try dsimp only

attribute [local irreducible] runOriginal0 runCandidate0 in
theorem paired0At (rest : Algebra Word) (rows : Nat) (fit : rows≤4)
    (b : RegionName→Nat) (s t : State Word)
    (dstA : rows≤b "vto_copy") (dstB : rows≤b "candidate_vto_copy")  :
    ∃ x y, StageResult (model rest) b (widthOriginal0 rows).surfaceBody
      (widthCandidate0 rows).surfaceBody ⟨"vto_copy","candidate_vto_copy",rows⟩ s t x y := by
  let a := runOriginal0 rest rows s
  let z := runCandidate0 rest rows t
  exact ⟨a.val,z.val,⟨a.property,safeOriginal0 rest rows s b dstA⟩,
    ⟨z.property,safeCandidate0 rest rows t b dstB⟩,
    (fun j h=>balanced0 rest rows s t fit ⟨j,h⟩),
    frameOriginal0 rest rows s,frameCandidate0 rest rows t⟩

theorem paired0 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (dstA : 4≤b "vto_copy") (dstB : 4≤b "candidate_vto_copy")  :
    ∃ x y, StageResult (model rest) b original0.surfaceBody candidate0.surfaceBody
      ⟨"vto_copy","candidate_vto_copy",4⟩ s t x y := by
  rw [←widthOriginal0_exact,←widthCandidate0_exact]
  exact paired0At rest 4 (Nat.le_refl _) b s t dstA dstB

#axiomsClean paired0

end
end VeriTile.Triton.FP.MLARotary.Prefix
