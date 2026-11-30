import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Loop
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Source

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def originalStage0Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage0 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage0_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vge" ∨ span≤off) :
    (originalStage0Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage0Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage0_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage0 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vge" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage0Exec rest span s).val=done :=
    Option.some.inj ((originalStage0Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage0_frame rest span s region off outside

def originalStage1Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage1 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage1_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vwhere" ∨ span≤off) :
    (originalStage1Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage1Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage1_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage1 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vwhere" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage1Exec rest span s).val=done :=
    Option.some.inj ((originalStage1Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage1_frame rest span s region off outside

def originalStage2Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage2 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage2_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vwhere_1" ∨ span≤off) :
    (originalStage2Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage2Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage2_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage2 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vwhere_1" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage2Exec rest span s).val=done :=
    Option.some.inj ((originalStage2Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage2_frame rest span s region off outside

def originalStage3Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage3 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage3_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vto_copy" ∨ span≤off) :
    (originalStage3Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage3Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage3_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage3 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vto_copy" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage3Exec rest span s).val=done :=
    Option.some.inj ((originalStage3Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage3_frame rest span s region off outside

def originalStage4Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage4 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage4_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vmax_1_value" ∨ span≤off) :
    (originalStage4Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage4Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage4_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage4 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vmax_1_value" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage4Exec rest span s).val=done :=
    Option.some.inj ((originalStage4Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage4_frame rest span s region off outside

def originalStage5Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage5 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage5_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vmax_1_index" ∨ span≤off) :
    (originalStage5Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage5Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage5_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage5 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vmax_1_index" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage5Exec rest span s).val=done :=
    Option.some.inj ((originalStage5Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage5_frame rest span s region off outside

def originalStage6Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage6 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage6_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vsub" ∨ span≤off) :
    (originalStage6Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage6Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage6_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage6 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vsub" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage6Exec rest span s).val=done :=
    Option.some.inj ((originalStage6Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage6_frame rest span s region off outside

def originalStage7Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage7 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage7_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vexp" ∨ span≤off) :
    (originalStage7Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage7Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage7_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage7 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vexp" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage7Exec rest span s).val=done :=
    Option.some.inj ((originalStage7Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage7_frame rest span s region off outside

def originalStage8Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage8 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage8_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vsum_1" ∨ span≤off) :
    (originalStage8Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage8Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage8_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage8 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vsum_1" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage8Exec rest span s).val=done :=
    Option.some.inj ((originalStage8Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage8_frame rest span s region off outside

def originalStage9Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage9 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage9_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vto_copy_1" ∨ span≤off) :
    (originalStage9Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage9Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage9_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage9 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vto_copy_1" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage9Exec rest span s).val=done :=
    Option.some.inj ((originalStage9Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage9_frame rest span s region off outside

def originalStage10Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage10 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage10_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vwhere_3" ∨ span≤off) :
    (originalStage10Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage10Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage10_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage10 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vwhere_3" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage10Exec rest span s).val=done :=
    Option.some.inj ((originalStage10Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage10_frame rest span s region off outside

def originalStage11Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage11 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage11_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vneg_1" ∨ span≤off) :
    (originalStage11Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage11Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage11_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage11 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vneg_1" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage11Exec rest span s).val=done :=
    Option.some.inj ((originalStage11Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage11_frame rest span s region off outside

def originalStage12Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage12 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage12_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vneg_2" ∨ span≤off) :
    (originalStage12Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage12Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage12_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage12 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vneg_2" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage12Exec rest span s).val=done :=
    Option.some.inj ((originalStage12Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage12_frame rest span s region off outside

def originalStage13Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage13 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage13_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vsub_3" ∨ span≤off) :
    (originalStage13Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage13Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage13_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage13 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vsub_3" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage13Exec rest span s).val=done :=
    Option.some.inj ((originalStage13Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage13_frame rest span s region off outside

def originalStage14Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage14 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage14_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vexp_1" ∨ span≤off) :
    (originalStage14Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage14Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage14_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage14 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vexp_1" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage14Exec rest span s).val=done :=
    Option.some.inj ((originalStage14Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage14_frame rest span s region off outside

def originalStage15Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage15 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage15_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vdiv" ∨ span≤off) :
    (originalStage15Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage15Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage15_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage15 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vdiv" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage15Exec rest span s).val=done :=
    Option.some.inj ((originalStage15Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage15_frame rest span s region off outside

def originalStage16Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage16 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage16_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vmul" ∨ span≤off) :
    (originalStage16Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage16Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage16_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage16 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vmul" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage16Exec rest span s).val=done :=
    Option.some.inj ((originalStage16Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage16_frame rest span s region off outside

def originalStage17Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage17 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage17_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vneg_3" ∨ span≤off) :
    (originalStage17Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage17Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage17_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage17 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vneg_3" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage17Exec rest span s).val=done :=
    Option.some.inj ((originalStage17Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage17_frame rest span s region off outside

def originalStage18Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage18 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage18_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vsum_2" ∨ span≤off) :
    (originalStage18Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage18Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage18_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage18 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vsum_2" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage18Exec rest span s).val=done :=
    Option.some.inj ((originalStage18Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage18_frame rest span s region off outside

def originalStage19Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage19 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage19_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vadd" ∨ span≤off) :
    (originalStage19Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage19Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage19_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage19 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vadd" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage19Exec rest span s).val=done :=
    Option.some.inj ((originalStage19Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage19_frame rest span s region off outside

def originalStage20Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage20 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage20_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vneg_4" ∨ span≤off) :
    (originalStage20Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage20Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage20_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage20 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vneg_4" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage20Exec rest span s).val=done :=
    Option.some.inj ((originalStage20Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage20_frame rest span s region off outside

def originalStage21Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage21 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage21,ComputeKernel.surfaceBody,run,step,one_range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage21_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vscatter_add" ∨ span≤off) :
    (originalStage21Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage21Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage21_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage21 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vscatter_add" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage21Exec rest span s).val=done :=
    Option.some.inj ((originalStage21Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage21_frame rest span s region off outside

def originalStage22Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage22 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage22_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vgather_1" ∨ span≤off) :
    (originalStage22Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage22Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage22_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage22 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vgather_1" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage22Exec rest span s).val=done :=
    Option.some.inj ((originalStage22Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage22_frame rest span s region off outside

def originalStage23Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage23 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage23_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vadd_1" ∨ span≤off) :
    (originalStage23Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage23Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage23_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage23 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vadd_1" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage23Exec rest span s).val=done :=
    Option.some.inj ((originalStage23Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage23_frame rest span s region off outside

def originalStage24Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage24 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage24_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vadd_2" ∨ span≤off) :
    (originalStage24Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage24Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage24_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage24 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vadd_2" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage24Exec rest span s).val=done :=
    Option.some.inj ((originalStage24Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage24_frame rest span s region off outside

def originalStage25Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage25 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage25,ComputeKernel.surfaceBody,run,step,one_range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage25_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vscatter" ∨ span≤off) :
    (originalStage25Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage25Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage25_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage25 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vscatter" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage25Exec rest span s).val=done :=
    Option.some.inj ((originalStage25Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage25_frame rest span s region off outside

def originalStage26Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage26 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage26_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vgather_2" ∨ span≤off) :
    (originalStage26Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage26Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage26_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage26 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vgather_2" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage26Exec rest span s).val=done :=
    Option.some.inj ((originalStage26Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage26_frame rest span s region off outside

def originalStage27Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage27 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage27_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vadd_3" ∨ span≤off) :
    (originalStage27Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage27Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage27_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage27 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vadd_3" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage27Exec rest span s).val=done :=
    Option.some.inj ((originalStage27Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage27_frame rest span s region off outside

def originalStage28Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage28 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage28_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vadd_4" ∨ span≤off) :
    (originalStage28Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage28Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage28_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage28 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vadd_4" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage28Exec rest span s).val=done :=
    Option.some.inj ((originalStage28Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage28_frame rest span s region off outside

def originalStage29Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage29 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage29,ComputeKernel.surfaceBody,run,step,one_range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage29_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vscatter_1" ∨ span≤off) :
    (originalStage29Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage29Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage29_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage29 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vscatter_1" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage29Exec rest span s).val=done :=
    Option.some.inj ((originalStage29Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage29_frame rest span s region off outside

def originalStage30Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage30 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage30_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vto_copy_2" ∨ span≤off) :
    (originalStage30Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage30Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage30_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage30 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vto_copy_2" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage30Exec rest span s).val=done :=
    Option.some.inj ((originalStage30Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage30_frame rest span s region off outside

def originalStage31Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage31 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage31,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape, State.setReg,
    indexed_supported,real_compare_supported,maxima] <;> rfl

theorem originalStage31_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"out" ∨ span≤off) :
    (originalStage31Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage31Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage31_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage31 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"out" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage31Exec rest span s).val=done :=
    Option.some.inj ((originalStage31Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage31_frame rest span s region off outside

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
