import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def widthCandidate51 (rows : Nat) : ComputeKernel :=
  let candidate_vmm_1_ptr : RegionName := "candidate_vmm_1"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  triton {
    r51_z = tl.arange($(rows))
    r51_value = tl.where((r51_z % $(192)) < $(128), tl.load($(candidate_vmm_1_ptr) + ((((((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) / $(131072)) % $(2)) * $(196608)) + (((((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1536)) + (((((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) / $(128)) % $(8)) * $(192)) + (((((r51_z / $(1536)) % $(256)) * $(1024)) + (((r51_z / $(192)) % $(8)) * $(128)) + ((r51_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vcat_ptr) + ((((((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) / $(65536)) % $(2)) * $(65536)) + (((((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) / $(64)) % $(8)) * $(8192)) + (((((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) / $(512)) % $(128)) * $(64)) + (((((r51_z / $(1536)) % $(256)) * $(512)) + (((r51_z / $(192)) % $(8)) * $(64)) + ((r51_z % $(192)) - $(128))) % $(64))), dtype=tl.bfloat16))
    r51_value = r51_value.to(tl.bfloat16)
    r51_value = tl.broadcast_to(r51_value, [$(rows)])
    tl.store($(candidate_vcat_2_ptr) + r51_z, r51_value)
  }

theorem widthCandidate51_exact : widthCandidate51 393216=candidate51 := rfl

def runCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate51 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safeCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 393216≤b "candidate_vmm_1") (read1 : 131072≤b "candidate_vcat") (fit : rows≤393216) (out : rows≤b "candidate_vcat_2") :
    Safety.traceSafeList (model rest) b (widthCandidate51 rows).surfaceBody s := by
  simp [widthCandidate51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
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

theorem frameCandidate51 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_2" ∨ rows ≤ i) :
    (runCandidate51 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate51]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_2" _ _ r i outside

#axiomsClean widthCandidate51_exact
#axiomsClean safeCandidate51
#axiomsClean frameCandidate51
end
end VeriTile.Triton.FP.NonAbsorbWideScore
