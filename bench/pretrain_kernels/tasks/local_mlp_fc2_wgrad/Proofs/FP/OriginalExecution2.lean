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

def execOriginal8 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageOriginal8 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageOriginal8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameOriginal8 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"vto_copy_2" ∨ rows≤off) :
    (execOriginal8 rest rows s).val.mem q off=s.mem q off := by
  simp only [execOriginal8]
  exact DenseRoundtrip.dense_frame rows "vto_copy_2" _ _ q off exterior

def execOriginal9 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageOriginal9 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageOriginal9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv, supports]
  rfl

theorem frameOriginal9 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"vmm_3" ∨ rows * 6144≤off) :
    (execOriginal9 rest rows s).val.mem q off=s.mem q off := by
  simp only [execOriginal9]
  exact DenseTile.matrix_frame rows 6144 "vmm_3" _ _ q off exterior

def execOriginal10 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run (profile rest) (stageOriginal10 rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [stageOriginal10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem frameOriginal10 (rest : Algebra Carrier) (rows : Nat) (s : State Carrier)
    (q : RegionName) (off : Nat) (exterior : q≠"out" ∨ rows≤off) :
    (execOriginal10 rest rows s).val.mem q off=s.mem q off := by
  simp only [execOriginal10]
  exact DenseRoundtrip.dense_frame rows "out" _ _ q off exterior


end
end VeriTile.Triton.FP.MLPConcatWgrad
