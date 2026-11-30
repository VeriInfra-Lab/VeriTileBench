import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixSource
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.Prefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model phaseBase castPosition int_position ordered_single_product)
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

private theorem high_phase_mod (j : Nat) (h : 4 ≤ j % 8) :
    (j % 8 - 4) % 4 = j % 4 := by omega

def widthCandidate10 (rows : Nat) : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  triton {
    r10_z = tl.arange($(rows))
    r10_value = tl.where((r10_z % $(8)) < $(4), tl.load($(candidate_vmul_1_ptr) + ((((r10_z / $(8)) % $(128)) * $(4)) + (((r10_z % $(8)) - $(0)) % $(4))), dtype=tl.float32), tl.load($(candidate_vmul_1_ptr) + ((((r10_z / $(8)) % $(128)) * $(4)) + (((r10_z % $(8)) - $(4)) % $(4))), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(rows)])
    tl.store($(candidate_vcat_1_ptr) + r10_z, r10_value)
  }

theorem widthCandidate10_exact : widthCandidate10 1024=candidate10 := rfl

def runCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate10 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  rfl

theorem safeCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (lower0 : 512≤b "candidate_vmul_1") (fit : rows≤1024) (out : rows≤b "candidate_vcat_1") :
    Safety.traceSafeList (model rest) b (widthCandidate10 rows).surfaceBody s := by
  simp [widthCandidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_1" ∨ rows ≤ i) :
    (runCandidate10 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate10]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_1" _ _ r i outside

#axiomsClean safeCandidate10
#axiomsClean frameCandidate10


theorem repeated_angle_at (rest : Algebra Word) (rows : Nat) (s : State Word) (j : Fin rows) :
    (runCandidate10 rest rows s).val.mem "candidate_vcat_1" j.val =
      Cell.mk .real ((s.mem "candidate_vmul_1" ((j.val/8%128)*4+j.val%4)).read .real) := by
  simp only [runCandidate10]
  rw [PointwiseScratch.dense_at rows "candidate_vcat_1" _ _ _ j.isLt]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,

    model,graphModel,graphScalar,phaseBase,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    ofFloat,toFloat]
  intro high
  rw [high_phase_mod j.val high]

#axiomsClean repeated_angle_at
end
end VeriTile.Triton.FP.MLARotary.Prefix
