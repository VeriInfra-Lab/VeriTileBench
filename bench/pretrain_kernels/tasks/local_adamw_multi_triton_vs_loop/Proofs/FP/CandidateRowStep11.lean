import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph.CandidateRowStep11

open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

structure Layout where
  stem : String
  read0 : RegionName
  read1 : RegionName
  result : RegionName

def code (layout : Layout) : ComputeKernel :=
  let candidate_vfma_7_ptr := layout.read1
  let candidate_vdiv_1_ptr := layout.read0
  let candidate_vfma_13_ptr := layout.result
  muon_register_template ["r23_z" => layout.stem ++ "_z",
    "r23_value" => layout.stem ++ "_value"]
  (triton {
    r23_z = tl.arange($(512))
    r23_value = tl.fma(tl.cast(-0.010000000000000002, tl.float32), tl.cast(tl.load($(candidate_vdiv_1_ptr) + r23_z, dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vfma_7_ptr) + r23_z, dtype=tl.float32), tl.float32))
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(512)])
    tl.store($(candidate_vfma_13_ptr) + r23_z, r23_value)
  })

def evaluate (layout : Layout) (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) (code layout).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem safe (layout : Layout) (rest : Algebra Word) (s : State Word)
    (read0Fits : bounds layout.read0 = 16384) (read1Fits : bounds layout.read1 = 16384) (resultFits : bounds layout.result = 16384) :
    Safety.traceSafeList (model rest) bounds (code layout).surfaceBody s := by
  simp [code,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,String.append_right_inj,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [read0Fits,read1Fits,resultFits]
      first
      | exact i.isLt.trans_le (by decide)

      | have hi:=i.isLt; omega

def execute (layout : Layout) (rest : Algebra Word) (s : State Word)
    (read0Fits : bounds layout.read0 = 16384) (read1Fits : bounds layout.read1 = 16384) (resultFits : bounds layout.result = 16384) :
    Execution (model rest) (code layout).surfaceBody [layout.result] s where
  finish := (evaluate layout rest s).val
  done := (evaluate layout rest s).property
  safe := safe layout rest s read0Fits read1Fits resultFits
  frame := by
    intro r offset outside
    have other : r≠layout.result := by simpa using outside
    simp only [evaluate]
    exact dense_frame 512 layout.result _ _ r offset (Or.inl other)

def plan (layout : Layout) (rest : Algebra Word)
    (read0Fits : bounds layout.read0 = 16384) (read1Fits : bounds layout.read1 = 16384) (resultFits : bounds layout.result = 16384) : Plan (model rest) :=
  ⟨(code layout).surfaceBody, [layout.result], fun s => execute layout rest s read0Fits read1Fits resultFits⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph.CandidateRowStep11
