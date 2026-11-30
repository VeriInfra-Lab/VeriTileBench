import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Source

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem originalStage9_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vlog" ∨ span≤off) :
    (originalStage9Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage9Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage9_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage9 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vlog" ∨ span≤off) :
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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem originalStage10_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vgather" ∨ span≤off) :
    (originalStage10Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage10Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage10_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage10 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vgather" ∨ span≤off) :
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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem originalStage11_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vsub_1" ∨ span≤off) :
    (originalStage11Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage11Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage11_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage11 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vsub_1" ∨ span≤off) :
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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem originalStage12_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vsub_2" ∨ span≤off) :
    (originalStage12Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage12Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage12_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage12 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vsub_2" ∨ span≤off) :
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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem originalStage13_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vneg" ∨ span≤off) :
    (originalStage13Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage13Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage13_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage13 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vneg" ∨ span≤off) :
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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem originalStage14_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vwhere_2" ∨ span≤off) :
    (originalStage14Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage14Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage14_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage14 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"vwhere_2" ∨ span≤off) :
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
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem originalStage15_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"out" ∨ span≤off) :
    (originalStage15Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage15Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage15_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (originalStage15 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"out" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (originalStage15Exec rest span s).val=done :=
    Option.some.inj ((originalStage15Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact originalStage15_frame rest span s region off outside

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
