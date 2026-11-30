import bench.pretrain_kernels.tasks.local_mlp_fc2_wgrad.Proofs.FP.Source

namespace VeriTile.Triton.FP.MLPConcatWgrad
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option pp.maxSteps 6000

def execCandidate0 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageCandidate0 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageCandidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameCandidate0 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"candidate_vmul" ∨ rows≤off) :
    (execCandidate0 rest rows s).val.mem q off=s.mem q off := by
  simp only [execCandidate0]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul" _ _ q off exterior

def execCandidate1 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageCandidate1 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageCandidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameCandidate1 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"candidate_vmul_1" ∨ rows≤off) :
    (execCandidate1 rest rows s).val.mem q off=s.mem q off := by
  simp only [execCandidate1]
  exact DenseRoundtrip.dense_frame rows "candidate_vmul_1" _ _ q off exterior

def execCandidate2 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageCandidate2 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageCandidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameCandidate2 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"candidate_vcat" ∨ rows≤off) :
    (execCandidate2 rest rows s).val.mem q off=s.mem q off := by
  simp only [execCandidate2]
  exact DenseRoundtrip.dense_frame rows "candidate_vcat" _ _ q off exterior

def execCandidate3 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageCandidate3 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageCandidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv, supports]
  rfl

theorem frameCandidate3 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"candidate_vmm" ∨ rows * 12288≤off) :
    (execCandidate3 rest rows s).val.mem q off=s.mem q off := by
  simp only [execCandidate3]
  exact DenseTile.matrix_frame rows 12288 "candidate_vmm" _ _ q off exterior


end
end VeriTile.Triton.FP.MLPConcatWgrad
