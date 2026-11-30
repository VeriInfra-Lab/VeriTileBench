import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Proofs.FP.Inputs
import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Proofs.FP.Rectangular
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.MatrixTrace

namespace VeriTile.Triton.FP.GeluComparison
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.mlp_gelu_exact_vs_tanh
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
open VeriTile.Triton.FP.MoETopKRenorm (safe_pure_list matrixScatter)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 7800000
set_option linter.unusedSimpArgs false

def firstDots (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) : State Carrier :=
  let x := inputTile s.mem
  let a := projected M dot x (firstWeight s.mem "gate")
  let b := projected M dot x (firstWeight s.mem "up")
  (s.setReg "g" .bf16 [16,1024] a).setReg "u" .bf16 [16,1024] b

theorem dot_run (M : Algebra Carrier) (dot : Generic.DotOracle) (available : Generic.DotSupport M dot)
    (s : State Carrier) (ready : Loaded s) : run M dotCode s=some (firstDots M dot s) := by
  have gate := available p32 (inputTile s.mem) (firstWeight s.mem "gate")
  have up := available p32 (inputTile s.mem) (firstWeight s.mem "up")
  simp [dotCode,program,source,Kernels.original,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,
    ready.x,ready.g,ready.u,gate,up,firstDots,projected,toFloat,ofFloat,Function.comp_apply] <;> rfl

theorem dot_safe (M : Algebra Carrier) (b : RegionName → Nat) (s : State Carrier) :
    Safety.traceSafeList M b dotCode s := by
  apply safe_pure_list
  intro stmt member
  simp [dotCode,program,source,Kernels.original,ComputeKernel.surfaceBody,List.mem_cons] at member
  rcases member with eq | eq <;> intro initial <;>
    simp [eq,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def]

def actState (M : Algebra Carrier) (candidate : Bool) (s : State Carrier)
    (g u : Values Carrier .bf16 [16,1024]) : State Carrier :=
  let a := fun i=>gelu M candidate (g i)
  let narrowed := fun i=>M.cast none .real .bf16 (a i)
  ((s.setReg "a" .real [16,1024] a).setReg "a" .bf16 [16,1024] narrowed).setReg
    "a" .bf16 [16,1024] (gated M candidate g u)

theorem gate_run (M : Algebra Carrier) (candidate : Bool) (s : State Carrier)
    (g u : Values Carrier .bf16 [16,1024])
    (hg : s.regs .bf16 [16,1024] "g"=some g) (hu : s.regs .bf16 [16,1024] "u"=some u) :
    run M (gateCode candidate) s=some (actState M candidate s g u) := by
  cases candidate <;>
    simp [gateCode,program,source,Kernels.original,Kernels.candidate,ComputeKernel.surfaceBody,
      run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,numeric,bop,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,ComputeDType.eraseDType,
      hg,hu,actState,gelu,sourceArg,gated,toFloat,ofFloat,Function.comp_apply,
      show (1.0:ℝ)=1 by norm_num]
  all_goals first
    | rfl
    | simp [gated,gelu,sourceArg,bop,Broadcast.leftIndex,Broadcast.rightIndex,Function.comp_apply,
        show (1.0:ℝ)=1 by norm_num] <;> rfl

theorem gate_safe (M : Algebra Carrier) (candidate : Bool) (b : RegionName → Nat) (s : State Carrier) :
    Safety.traceSafeList M b (gateCode candidate) s := by
  apply safe_pure_list
  intro stmt member
  cases candidate <;>
    simp [gateCode,program,source,Kernels.original,Kernels.candidate,ComputeKernel.surfaceBody,List.mem_cons] at member
  all_goals
    rcases member with eq | eq | eq <;> intro initial <;>
      simp [eq,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def]

def outState (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier)
    (a : Values Carrier .bf16 [16,1024]) (d : Values Carrier .bf16 [1024,2048]) : State Carrier :=
  let y := projected M dot a d
  rectangularWrite "out" (fun i=>Cell.mk .bf16 (y i)) (s.setReg "y" .bf16 [16,2048] y)

theorem out_run (M : Algebra Carrier) (dot : Generic.DotOracle) (available : Generic.DotSupport M dot)
    (s : State Carrier) (axes : Axes s) (a : Values Carrier .bf16 [16,1024]) (d : Values Carrier .bf16 [1024,2048])
    (ha : s.regs .bf16 [16,1024] "a"=some a) (hd : s.regs .bf16 [1024,2048] "wd"=some d) :
    run M outCode s=some (outState M dot s a d) := by
  have dotDone := available p32 a d
  unfold outState
  rw [←rectangular_eq]
  simp [outCode,program,source,Kernels.original,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,ComputeDType.eraseDType,Region.cast,
    store,State.scatter_regs,axes.row,axes.hidden,ha,hd,dotDone,projected,matrixScatter,
    toFloat,ofFloat,Function.comp_apply] <;> rfl

theorem out_safe (M : Algebra Carrier) (dot : Generic.DotOracle) (available : Generic.DotSupport M dot)
    (b : RegionName → Nat) (valid : Bounds b) (s : State Carrier) (axes : Axes s)
    (a : Values Carrier .bf16 [16,1024]) (d : Values Carrier .bf16 [1024,2048])
    (ha : s.regs .bf16 [16,1024] "a"=some a) (hd : s.regs .bf16 [1024,2048] "wd"=some d) :
    Safety.traceSafeList M b outCode s := by
  have dotDone := available p32 a d
  simp [outCode,program,source,Kernels.original,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    step,run,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,numeric,bop,Region.cast,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,ComputeDType.eraseDType,
    axes.row,axes.hidden,ha,hd,dotDone,store,State.scatter_regs]
  intro r c
  have hr:=r.isLt
  have hc:=c.isLt
  exact Nat.lt_of_lt_of_le (by omega) valid.output

#axiomsClean gate_run
#axiomsClean gate_safe
#axiomsClean out_safe
end
end VeriTile.Triton.FP.GeluComparison
