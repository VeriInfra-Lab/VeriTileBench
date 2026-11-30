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

def widthCandidate52 (rows : Nat) : ComputeKernel :=
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  let candidate_vbmm_ptr : RegionName := "candidate_vbmm"
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  triton {
    r52_z = tl.arange($(rows))
    r52_value = tl.where((r52_z % $(192)) < $(128), tl.load($(candidate_vbmm_ptr) + ((((((((r52_z / $(1536)) % $(256)) * $(1024)) + (((r52_z / $(192)) % $(8)) * $(128)) + ((r52_z % $(192)) - $(0))) / $(1024)) % $(256)) * $(1024)) + (((((((r52_z / $(1536)) % $(256)) * $(1024)) + (((r52_z / $(192)) % $(8)) * $(128)) + ((r52_z % $(192)) - $(0))) / $(128)) % $(8)) * $(128)) + (((((r52_z / $(1536)) % $(256)) * $(1024)) + (((r52_z / $(192)) % $(8)) * $(128)) + ((r52_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vcat_1_ptr) + ((((((((r52_z / $(1536)) % $(256)) * $(64)) + ((r52_z % $(192)) - $(128))) / $(8192)) % $(2)) * $(8192)) + (((((((r52_z / $(1536)) % $(256)) * $(64)) + ((r52_z % $(192)) - $(128))) / $(64)) % $(128)) * $(64)) + (((((r52_z / $(1536)) % $(256)) * $(64)) + ((r52_z % $(192)) - $(128))) % $(64))), dtype=tl.bfloat16))
    r52_value = r52_value.to(tl.bfloat16)
    r52_value = tl.broadcast_to(r52_value, [$(rows)])
    tl.store($(candidate_vcat_3_ptr) + r52_z, r52_value)
  }

theorem widthCandidate52_exact : widthCandidate52 393216=candidate52 := rfl

def runCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (widthCandidate52 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [widthCandidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safeCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 262144≤b "candidate_vbmm") (read1 : 16384≤b "candidate_vcat_1") (fit : rows≤393216) (out : rows≤b "candidate_vcat_3") :
    Safety.traceSafeList (model rest) b (widthCandidate52 rows).surfaceBody s := by
  simp [widthCandidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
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

theorem frameCandidate52 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vcat_3" ∨ rows ≤ i) :
    (runCandidate52 rest rows s).val.mem r i=s.mem r i := by
  simp only [runCandidate52]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_3" _ _ r i outside

#axiomsClean widthCandidate52_exact
#axiomsClean safeCandidate52
#axiomsClean frameCandidate52
end
end VeriTile.Triton.FP.NonAbsorbWideScore
