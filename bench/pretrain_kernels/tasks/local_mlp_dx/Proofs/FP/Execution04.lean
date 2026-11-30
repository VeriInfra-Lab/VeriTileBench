import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Source

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option pp.maxSteps 6000

def execOriginal16 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageOriginal16 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageOriginal16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv, supports]
  rfl

theorem frameOriginal16 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"vmm_5" ∨ rows * 2048≤off) :
    (execOriginal16 rest rows s).val.mem q off=s.mem q off := by
  simp only [execOriginal16]
  exact DenseTile.matrix_frame rows 2048 "vmm_5" _ _ q off exterior

def execOriginal17 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageOriginal17 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageOriginal17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameOriginal17 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"vadd" ∨ rows≤off) :
    (execOriginal17 rest rows s).val.mem q off=s.mem q off := by
  simp only [execOriginal17]
  exact DenseRoundtrip.dense_frame rows "vadd" _ _ q off exterior

def execOriginal18 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageOriginal18 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageOriginal18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameOriginal18 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"out" ∨ rows≤off) :
    (execOriginal18 rest rows s).val.mem q off=s.mem q off := by
  simp only [execOriginal18]
  exact DenseRoundtrip.dense_frame rows "out" _ _ q off exterior


end
end VeriTile.Triton.FP.MLPBackwardDX
