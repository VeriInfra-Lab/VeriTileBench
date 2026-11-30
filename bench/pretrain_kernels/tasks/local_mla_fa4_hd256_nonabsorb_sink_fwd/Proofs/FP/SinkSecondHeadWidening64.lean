import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage

namespace VeriTile.Triton.FP.HD256NonAbsorbScore.SinkSecondHeadWidening
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate64 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  let candidate_vto_copy_26_ptr : RegionName := "candidate_vto_copy_26"
  triton {
    r68_z = tl.arange($(rows))
    r68_value = tl.load($(candidate_vcat_2_ptr) + ((((r68_z / $(256)) % $(128)) * $(2048)) + (((r68_z / $(32768)) % $(8)) * $(256)) + (r68_z % $(256)) + $(262144)), dtype=tl.bfloat16)
    r68_value = r68_value.to(tl.float32)
    r68_value = tl.broadcast_to(r68_value, [$(rows)])
    tl.store($(candidate_vto_copy_26_ptr) + r68_z, r68_value)
  }

theorem widthCandidate64_exact : (widthCandidate64 262144).surfaceBody =
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 350).take 5) := rfl

def runCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (projectionModel rest) (widthCandidate64 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate64,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat]
  try rfl

theorem safeCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 524288≤b "candidate_vcat_2") (fit : rows≤262144) (out : rows≤b "candidate_vto_copy_26") :
    Safety.traceSafeList (projectionModel rest) b (widthCandidate64 rows).surfaceBody s := by
  simp [widthCandidate64,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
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

theorem frameCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vto_copy_26" ∨ rows ≤ i) :
    (runCandidate64 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate64]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_26" _ _ r i outside

#axiomsClean widthCandidate64_exact
#axiomsClean safeCandidate64
#axiomsClean frameCandidate64

theorem stageWordsCandidate64 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (source : MemoryAs s "candidate_vcat_2" 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0))))) :
    MemoryAs (runCandidate64 rest rows s).val "candidate_vto_copy_26" rows
      (fun a => fp (headLane32 Bool.true (decide (a % 256 = 0)))) := by
  intro i inside
  simp only [runCandidate64]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_26" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : i/256%128*2048+i/32768%8*256+i%256+262144<524288 := by omega
  have lane : (i/256%128*2048+i/32768%8*256+i%256+262144)%256=i%256 := by omega
  rw [source _ address,read_bf,lane]
  rfl


#axiomsClean stageWordsCandidate64

end
end VeriTile.Triton.FP.HD256NonAbsorbScore.SinkSecondHeadWidening
