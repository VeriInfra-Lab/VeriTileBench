import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Source

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def candidateStage0Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage0 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage0_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vge" ∨ span≤off) :
    (candidateStage0Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage0Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage0_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage0 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vge" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage0Exec rest span s).val=done :=
    Option.some.inj ((candidateStage0Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage0_frame rest span s region off outside

def candidateStage1Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage1 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage1_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vwhere" ∨ span≤off) :
    (candidateStage1Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage1Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage1_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage1 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vwhere" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage1Exec rest span s).val=done :=
    Option.some.inj ((candidateStage1Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage1_frame rest span s region off outside

def candidateStage2Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage2 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage2_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vto_copy" ∨ span≤off) :
    (candidateStage2Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage2Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage2_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage2 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vto_copy" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage2Exec rest span s).val=done :=
    Option.some.inj ((candidateStage2Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage2_frame rest span s region off outside

def candidateStage3Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage3 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage3_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vne" ∨ span≤off) :
    (candidateStage3Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage3Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage3_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage3 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vne" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage3Exec rest span s).val=done :=
    Option.some.inj ((candidateStage3Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage3_frame rest span s region off outside

def candidateStage4Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage4 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage4_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vmax_1_value" ∨ span≤off) :
    (candidateStage4Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage4Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage4_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage4 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vmax_1_value" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage4Exec rest span s).val=done :=
    Option.some.inj ((candidateStage4Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage4_frame rest span s region off outside

def candidateStage5Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage5 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage5_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vmax_1_index" ∨ span≤off) :
    (candidateStage5Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage5Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage5_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage5 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vmax_1_index" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage5Exec rest span s).val=done :=
    Option.some.inj ((candidateStage5Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage5_frame rest span s region off outside

def candidateStage6Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage6 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage6_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vsub" ∨ span≤off) :
    (candidateStage6Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage6Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage6_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage6 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vsub" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage6Exec rest span s).val=done :=
    Option.some.inj ((candidateStage6Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage6_frame rest span s region off outside

def candidateStage7Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage7 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage7_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vexp" ∨ span≤off) :
    (candidateStage7Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage7Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage7_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage7 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vexp" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage7Exec rest span s).val=done :=
    Option.some.inj ((candidateStage7Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage7_frame rest span s region off outside

def candidateStage8Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage8 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage8_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vsum_1" ∨ span≤off) :
    (candidateStage8Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage8Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage8_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage8 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vsum_1" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage8Exec rest span s).val=done :=
    Option.some.inj ((candidateStage8Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage8_frame rest span s region off outside

def candidateStage9Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage9 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage9_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vclamp_min" ∨ span≤off) :
    (candidateStage9Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage9Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage9_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage9 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vclamp_min" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage9Exec rest span s).val=done :=
    Option.some.inj ((candidateStage9Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage9_frame rest span s region off outside

def candidateStage10Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage10 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage10_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vgather" ∨ span≤off) :
    (candidateStage10Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage10Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage10_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage10 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vgather" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage10Exec rest span s).val=done :=
    Option.some.inj ((candidateStage10Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage10_frame rest span s region off outside

def candidateStage11Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage11 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage11_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vsub_1" ∨ span≤off) :
    (candidateStage11Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage11Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage11_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage11 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vsub_1" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage11Exec rest span s).val=done :=
    Option.some.inj ((candidateStage11Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage11_frame rest span s region off outside

def candidateStage12Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage12 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage12_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vlog" ∨ span≤off) :
    (candidateStage12Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage12Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage12_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage12 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vlog" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage12Exec rest span s).val=done :=
    Option.some.inj ((candidateStage12Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage12_frame rest span s region off outside

def candidateStage13Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage13 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage13_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vsub_2" ∨ span≤off) :
    (candidateStage13Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage13Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage13_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage13 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vsub_2" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage13Exec rest span s).val=done :=
    Option.some.inj ((candidateStage13Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage13_frame rest span s region off outside

def candidateStage14Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage14 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage14_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vneg" ∨ span≤off) :
    (candidateStage14Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage14Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage14_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage14 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vneg" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage14Exec rest span s).val=done :=
    Option.some.inj ((candidateStage14Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage14_frame rest span s region off outside

def candidateStage15Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage15 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage15_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vwhere_2" ∨ span≤off) :
    (candidateStage15Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage15Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage15_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage15 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"candidate_vwhere_2" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage15Exec rest span s).val=done :=
    Option.some.inj ((candidateStage15Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage15_frame rest span s region off outside

def candidateStage16Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (candidateStage16 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateStage16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,
    indexed_supported,maxima] <;> rfl

theorem candidateStage16_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"out" ∨ span≤off) :
    (candidateStage16Exec rest span s).val.mem region off=s.mem region off := by
  simp only [candidateStage16Exec]
  exact dense_frame span _ _ _ region off outside

theorem candidateStage16_frame_run (rest : Algebra Carrier) (span : Nat) (s done : State Carrier)
    (ran : run (model rest) (candidateStage16 span).surfaceBody s = some done)
    (region : RegionName) (off : Nat) (outside : region≠"out" ∨ span≤off) :
    done.mem region off=s.mem region off := by
  have unique : (candidateStage16Exec rest span s).val=done :=
    Option.some.inj ((candidateStage16Exec rest span s).property.symm.trans ran)
  rw [←unique]
  exact candidateStage16_frame rest span s region off outside

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
