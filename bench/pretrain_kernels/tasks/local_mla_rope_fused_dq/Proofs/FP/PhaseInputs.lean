import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixSource
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model phaseBase castPosition int_position nat_position ordered_single_product)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
  renaming model -> graphModel, scalar -> graphScalar
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthOriginal5 (rows : Nat) : ComputeKernel :=
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  triton {
    r5_z = tl.arange($(rows))
    r5_value = tl.toReal(tl.cast(r5_z, tl.int64))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(rows)])
    tl.store($(vto_copy_4_ptr) + r5_z, r5_value)
  }

theorem widthOriginal5_exact : widthOriginal5 128=original5 := rfl

def runOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthOriginal5 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (out : rows≤b "vto_copy_4") :
    Safety.traceSafeList (model rest) b (widthOriginal5 rows).surfaceBody s := by
  simp [widthOriginal5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  intro j
  exact j.isLt.trans_le out


theorem frameOriginal5 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"vto_copy_4" ∨ rows ≤ i) :
    (runOriginal5 rest rows s).val.mem r i=s.mem r i := by
  simp only [runOriginal5]
  exact DenseRoundtrip.dense_frame rows "vto_copy_4" _ _ r i outside

#axiomsClean safeOriginal5
#axiomsClean frameOriginal5

def widthCandidate5 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r5_z = tl.arange($(rows))
    r5_value = (((r5_z / $(4)) % $(128)) * tl.load($(candidate_vmul_ptr) + (r5_z % $(4)), dtype=tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(rows)])
    tl.store($(candidate_vmul_1_ptr) + r5_z, r5_value)
  }

theorem widthCandidate5_exact : widthCandidate5 512=candidate5 := rfl

def runCandidate5 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate5 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate5 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 4≤b "candidate_vmul") (fit : rows≤512) (out : rows≤b "candidate_vmul_1") :
    Safety.traceSafeList (model rest) b (widthCandidate5 rows).surfaceBody s := by
  simp [widthCandidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate5 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vmul_1" ∨ rows ≤ i) :
    (runCandidate5 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate5]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_1" _ _ r i outside

#axiomsClean safeCandidate5
#axiomsClean frameCandidate5


theorem position_word_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runOriginal5 rest rows s).val.mem "vto_copy_4" i.val=Cell.mk .real (castPosition i.val) := by
  simp only [runOriginal5]
  rw [PointwiseScratch.dense_at rows "vto_copy_4" _ _ _ i.isLt]
  simp [int_position,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    model,graphModel,graphScalar,phaseBase,castPosition]
  all_goals rfl

theorem candidate_phase_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runCandidate5 rest rows s).val.mem "candidate_vmul_1" i.val =
      Cell.mk .real (VeriTile.Triton.FP.PermutePair.store32
        (FP.mul .ieeeValue (castPosition (i.val/4%128)).f32
          ((s.mem "candidate_vmul" (i.val%4)).read .real).f32)) := by
  simp only [runCandidate5]
  rw [PointwiseScratch.dense_at rows "candidate_vmul_1" _ _ _ i.isLt]
  simp [nat_position,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    model,graphModel,graphScalar,phaseBase,VeriTile.Triton.FP.PermuteProbabilityPair.model]
  all_goals rfl

#axiomsClean position_word_at
#axiomsClean candidate_phase_at
end
end VeriTile.Triton.FP.MLARotary.Prefix
