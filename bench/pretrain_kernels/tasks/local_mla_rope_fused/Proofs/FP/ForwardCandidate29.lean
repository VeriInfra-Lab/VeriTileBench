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

def widthCandidate29 (rows : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  let candidate_vcat_5_ptr : RegionName := "candidate_vcat_5"
  triton {
    r29_z = tl.arange($(rows))
    r29_value = tl.where((r29_z % $(24)) < $(16), tl.load($(input1_ptr) + ((((r29_z / $(288)) % $(2)) * $(49152)) + (((r29_z / $(24)) % $(12)) * $(4096)) + (((r29_z / $(576)) % $(128)) * $(32)) + (((r29_z % $(24)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(candidate_vcat_4_ptr) + ((((r29_z / $(576)) % $(128)) * $(16)) + (((r29_z / $(288)) % $(2)) * $(8)) + (((r29_z % $(24)) - $(16)) % $(8))), dtype=tl.bfloat16))
    r29_value = r29_value.to(tl.bfloat16)
    r29_value = tl.broadcast_to(r29_value, [$(rows)])
    tl.store($(candidate_vcat_5_ptr) + r29_z, r29_value)
  }

theorem widthCandidate29_exact : widthCandidate29 73728=candidate29 := rfl

def runCandidate29 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate29 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate29 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 98304≤b "input1") (read1 : 2048≤b "candidate_vcat_4") (fit : rows≤73728) (out : rows≤b "candidate_vcat_5") :
    Safety.traceSafeList (model rest) b (widthCandidate29 rows).surfaceBody s := by
  simp [widthCandidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate29 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_5" ∨ rows ≤ i) :
    (runCandidate29 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate29]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_5" _ _ r i outside

#axiomsClean safeCandidate29
#axiomsClean frameCandidate29


end
end VeriTile.Triton.FP.MLARotary.Forward
