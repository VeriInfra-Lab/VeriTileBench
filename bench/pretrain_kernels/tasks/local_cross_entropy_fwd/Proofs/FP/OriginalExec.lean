import bench.pretrain_kernels.tasks.local_cross_entropy_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_cross_entropy_fwd.Proofs.FP.Source

namespace VeriTile.Triton.FP.LocalCrossEntropy
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 11500
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

def originalStage0Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage0 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage0_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vto_copy" ∨ span≤off) :
    (originalStage0Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage0Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage1Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage1 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage1_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vmax_1_value" ∨ span≤off) :
    (originalStage1Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage1Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage2Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage2 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage2_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vmax_1_index" ∨ span≤off) :
    (originalStage2Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage2Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage3Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage3 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage3_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vsub" ∨ span≤off) :
    (originalStage3Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage3Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage4Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage4 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage4_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vexp" ∨ span≤off) :
    (originalStage4Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage4Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage5Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage5 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage5_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vsum_1" ∨ span≤off) :
    (originalStage5Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage5Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage6Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage6 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage6_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vlog" ∨ span≤off) :
    (originalStage6Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage6Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage7Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage7 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage7_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vgather" ∨ span≤off) :
    (originalStage7Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage7Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage8Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage8 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage8_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vsub_1" ∨ span≤off) :
    (originalStage8Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage8Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage9Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage9 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage9_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vsub_2" ∨ span≤off) :
    (originalStage9Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage9Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage10Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage10 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage10_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"vneg" ∨ span≤off) :
    (originalStage10Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage10Exec]
  exact dense_frame span _ _ _ region off outside

def originalStage11Exec (rest : Algebra Carrier) (span : Nat) (s : State Carrier) :
    {t : State Carrier // run (model rest) (originalStage11 span).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalStage11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,
    Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima]
  rfl

theorem originalStage11_frame (rest : Algebra Carrier) (span : Nat) (s : State Carrier)
    (region : RegionName) (off : Nat) (outside : region≠"out" ∨ span≤off) :
    (originalStage11Exec rest span s).val.mem region off=s.mem region off := by
  simp only [originalStage11Exec]
  exact dense_frame span _ _ _ region off outside

theorem originalStage0_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage0 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vto_copy" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage0Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage0_frame rest span before region off outside)

theorem originalStage1_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage1 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vmax_1_value" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage1Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage1_frame rest span before region off outside)

theorem originalStage2_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage2 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vmax_1_index" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage2Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage2_frame rest span before region off outside)

theorem originalStage3_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage3 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vsub" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage3Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage3_frame rest span before region off outside)

theorem originalStage4_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage4 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vexp" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage4Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage4_frame rest span before region off outside)

theorem originalStage5_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage5 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vsum_1" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage5Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage5_frame rest span before region off outside)

theorem originalStage6_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage6 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vlog" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage6Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage6_frame rest span before region off outside)

theorem originalStage7_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage7 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vgather" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage7Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage7_frame rest span before region off outside)

theorem originalStage8_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage8 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vsub_1" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage8Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage8_frame rest span before region off outside)

theorem originalStage9_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage9 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vsub_2" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage9Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage9_frame rest span before region off outside)

theorem originalStage10_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage10 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"vneg" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage10Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage10_frame rest span before region off outside)

theorem originalStage11_frame_run (rest : Algebra Carrier) (span : Nat) (before after : State Carrier)
    (ran : run (model rest) (originalStage11 span).surfaceBody before=some after)
    (region : RegionName) (off : Nat) (outside : region≠"out" ∨ span≤off) :
    after.mem region off=before.mem region off := by
  let chosen := originalStage11Exec rest span before
  have same : chosen.val=after := Option.some.inj (chosen.property.symm.trans ran)
  exact (congrArg (fun state : State Carrier => state.mem region off) same.symm).trans
    (originalStage11_frame rest span before region off outside)

end
end VeriTile.Triton.FP.LocalCrossEntropy
