import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBinding
import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.support.FP.DenseRoundtrip
namespace VeriTile.Triton.FP.MLARotary.Forward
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

def widthCandidate28 (rows : Nat) : ComputeKernel :=
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  triton {
    r28_z = tl.arange($(rows))
    r28_value = tl.where((r28_z % $(8)) < $(4), tl.load($(candidate_vsub_1_ptr) + ((((r28_z / $(16)) % $(128)) * $(8)) + (((r28_z / $(8)) % $(2)) * $(4)) + (((r28_z % $(8)) - $(0)) % $(4))), dtype=tl.bfloat16), tl.load($(candidate_vadd_1_ptr) + ((((r28_z / $(16)) % $(128)) * $(8)) + (((r28_z / $(8)) % $(2)) * $(4)) + (((r28_z % $(8)) - $(4)) % $(4))), dtype=tl.bfloat16))
    r28_value = r28_value.to(tl.bfloat16)
    r28_value = tl.broadcast_to(r28_value, [$(rows)])
    tl.store($(candidate_vcat_4_ptr) + r28_z, r28_value)
  }

theorem widthCandidate28_exact : widthCandidate28 2048=candidate28 := rfl

def runCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate28 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 1024≤b "candidate_vsub_1") (read1 : 1024≤b "candidate_vadd_1") (fit : rows≤2048) (out : rows≤b "candidate_vcat_4") :
    Safety.traceSafeList (model rest) b (widthCandidate28 rows).surfaceBody s := by
  simp [widthCandidate28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate28 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_4" ∨ rows ≤ i) :
    (runCandidate28 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate28]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_4" _ _ r i outside

#axiomsClean safeCandidate28
#axiomsClean frameCandidate28


end
end VeriTile.Triton.FP.MLARotary.Forward
