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

def widthCandidate30 (rows : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  let candidate_vcat_5_ptr : RegionName := "candidate_vcat_5"
  let candidate_vcat_6_ptr : RegionName := "candidate_vcat_6"
  triton {
    r30_z = tl.arange($(rows))
    r30_value = tl.where((r30_z % $(64)) < $(24), tl.load($(candidate_vcat_3_ptr) + ((((r30_z / $(1536)) % $(128)) * $(576)) + (((r30_z / $(768)) % $(2)) * $(288)) + (((r30_z / $(64)) % $(12)) * $(24)) + (((r30_z % $(64)) - $(0)) % $(24))), dtype=tl.bfloat16), tl.where((r30_z % $(64)) < $(48), tl.load($(candidate_vcat_5_ptr) + ((((r30_z / $(1536)) % $(128)) * $(576)) + (((r30_z / $(768)) % $(2)) * $(288)) + (((r30_z / $(64)) % $(12)) * $(24)) + (((r30_z % $(64)) - $(24)) % $(24))), dtype=tl.bfloat16), tl.load($(input1_ptr) + ((((r30_z / $(768)) % $(2)) * $(49152)) + (((r30_z / $(64)) % $(12)) * $(4096)) + (((r30_z / $(1536)) % $(128)) * $(32)) + ((((r30_z % $(64)) - $(48)) + $(16)) % $(32))), dtype=tl.bfloat16)))
    r30_value = r30_value.to(tl.bfloat16)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(candidate_vcat_6_ptr) + r30_z, r30_value)
  }

theorem widthCandidate30_exact : widthCandidate30 196608=candidate30 := rfl

def runCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate30 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 73728≤b "candidate_vcat_3") (read1 : 73728≤b "candidate_vcat_5") (read2 : 98304≤b "input1") (fit : rows≤196608) (out : rows≤b "candidate_vcat_6") :
    Safety.traceSafeList (model rest) b (widthCandidate30 rows).surfaceBody s := by
  simp [widthCandidate30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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
    | refine Nat.lt_of_lt_of_le ?_ read2
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate30 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_6" ∨ rows ≤ i) :
    (runCandidate30 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate30]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_6" _ _ r i outside

#axiomsClean safeCandidate30
#axiomsClean frameCandidate30


end
end VeriTile.Triton.FP.MLARotary.Forward
