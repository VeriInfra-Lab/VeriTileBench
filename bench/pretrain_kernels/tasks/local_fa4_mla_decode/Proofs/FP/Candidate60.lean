import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate60 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  triton {
    r60_z = tl.arange($(rows))
    r60_value = tl.where(((r60_z / $(4096)) % $(4)) < $(1), tl.load($(candidate_vmm_ptr) + ((((((r60_z / $(512)) % $(8)) + (((r60_z / $(4096)) % $(4)) - $(0))) % $(8)) * $(512)) + (r60_z % $(512))), dtype=tl.bfloat16), tl.where(((r60_z / $(4096)) % $(4)) < $(2), tl.load($(candidate_vmm_1_ptr) + ((((((r60_z / $(512)) % $(8)) + (((r60_z / $(4096)) % $(4)) - $(1))) % $(8)) * $(512)) + (r60_z % $(512))), dtype=tl.bfloat16), tl.where(((r60_z / $(4096)) % $(4)) < $(3), tl.load($(candidate_vmm_2_ptr) + ((((((r60_z / $(512)) % $(8)) + (((r60_z / $(4096)) % $(4)) - $(2))) % $(8)) * $(512)) + (r60_z % $(512))), dtype=tl.bfloat16), tl.load($(candidate_vmm_3_ptr) + ((((((r60_z / $(512)) % $(8)) + (((r60_z / $(4096)) % $(4)) - $(3))) % $(8)) * $(512)) + (r60_z % $(512))), dtype=tl.bfloat16))))
    r60_value = r60_value.to(tl.bfloat16)
    r60_value = tl.broadcast_to(r60_value, [$(rows)])
    tl.store($(candidate_vcat_ptr) + r60_z, r60_value)
  }

theorem widthCandidate60_exact : widthCandidate60 16384=candidate60 := rfl

def runCandidate60 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate60 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real]
  try rfl

theorem safeCandidate60 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 4096≤b "candidate_vmm") (read1 : 4096≤b "candidate_vmm_1") (read2 : 4096≤b "candidate_vmm_2") (read3 : 4096≤b "candidate_vmm_3") (fit : rows≤16384) (out : rows≤b "candidate_vcat") :
    Safety.traceSafeList (model rest) b (widthCandidate60 rows).surfaceBody s := by
  simp [widthCandidate60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read2
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read3
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frameCandidate60 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "candidate_vcat") (rows ≤ i)) :
    (runCandidate60 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate60]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat" _ _ r i outside

#axiomsClean widthCandidate60_exact
#axiomsClean safeCandidate60
#axiomsClean frameCandidate60
end
end VeriTile.Triton.FP.FA4MLA.Decode
