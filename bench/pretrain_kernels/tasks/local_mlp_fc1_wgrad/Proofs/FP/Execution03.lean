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

def execOriginal12 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageOriginal12 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv, supports]
  rfl

theorem frameOriginal12 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"vmm_4" ∨ rows * 2048≤off) :
    (execOriginal12 rest rows s).val.mem q off=s.mem q off := by
  simp only [execOriginal12]
  exact DenseTile.matrix_frame rows 2048 "vmm_4" _ _ q off exterior

def execOriginal13 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageOriginal13 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageOriginal13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameOriginal13 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"out" ∨ rows≤off) :
    (execOriginal13 rest rows s).val.mem q off=s.mem q off := by
  simp only [execOriginal13]
  exact DenseRoundtrip.dense_frame rows "out" _ _ q off exterior


end
end VeriTile.Triton.FP.MLPBackwardFC1
