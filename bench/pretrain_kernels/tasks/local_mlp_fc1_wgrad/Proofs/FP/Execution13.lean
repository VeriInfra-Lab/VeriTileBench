import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Source

namespace VeriTile.Triton.FP.MLPBackwardFC1
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option pp.maxSteps 6000

def execCandidate12 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageCandidate12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameCandidate12 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"candidate_vto_copy_4" ∨ rows≤off) :
    (execCandidate12 rest rows s).val.mem q off=s.mem q off := by
  simp only [execCandidate12]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_4" _ _ q off exterior

def execCandidate13 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageCandidate13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageCandidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameCandidate13 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"candidate_vsilu_backward" ∨ rows≤off) :
    (execCandidate13 rest rows s).val.mem q off=s.mem q off := by
  simp only [execCandidate13]
  exact DenseRoundtrip.dense_frame rows "candidate_vsilu_backward" _ _ q off exterior

def execCandidate14 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageCandidate14 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageCandidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameCandidate14 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"candidate_vto_copy_5" ∨ rows≤off) :
    (execCandidate14 rest rows s).val.mem q off=s.mem q off := by
  simp only [execCandidate14]
  exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_5" _ _ q off exterior

def execCandidate15 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageCandidate15 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageCandidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameCandidate15 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"candidate_vcat_1" ∨ rows≤off) :
    (execCandidate15 rest rows s).val.mem q off=s.mem q off := by
  simp only [execCandidate15]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat_1" _ _ q off exterior


end
end VeriTile.Triton.FP.MLPBackwardFC1
