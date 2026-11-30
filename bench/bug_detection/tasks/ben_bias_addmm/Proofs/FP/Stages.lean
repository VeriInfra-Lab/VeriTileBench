import bench.bug_detection.tasks.ben_bias_addmm.Proofs.FP.Model
namespace VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph
open VeriTile Triton FP.Structural FP.DenseRoundtrip FP.PointwiseScratch
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
def originalSource (rows cols width : Nat) : ComputeKernel :=
  let x_ptr : RegionName := "x"
  let weight_ptr : RegionName := "weight"
  let bias_ptr : RegionName := "bias"
  let out_ptr : RegionName := "out"
  triton {
    r = tl.arange($(rows))
    k = tl.arange($(width))
    j = tl.arange($(cols))
    x = tl.load($(x_ptr) + r[:, None] * $(width) + (k)[None, :], dtype=tl.bfloat16)
    w = tl.load($(weight_ptr) + (j)[None, :] * $(width) + (k)[:, None], dtype=tl.bfloat16)
    y = tl.dot(x, w).to(tl.bfloat16)
    bias = tl.load($(bias_ptr) + j, dtype=tl.bfloat16)
    y = (y + bias).to(tl.bfloat16)
    tl.store($(out_ptr) + r[:, None] * $(cols) + (j)[None, :], y)
  }

def candidateSource (rows cols width : Nat) : ComputeKernel :=
  let x_ptr : RegionName := "x"
  let weight_ptr : RegionName := "weight"
  let bias_ptr : RegionName := "bias"
  let out_ptr : RegionName := "out"
  triton {
    r = tl.arange($(rows))
    k = tl.arange($(width))
    j = tl.arange($(cols))
    x = tl.load($(x_ptr) + r[:, None] * $(width) + (k)[None, :], dtype=tl.bfloat16)
    w = tl.load($(weight_ptr) + (j)[None, :] * $(width) + (k)[:, None], dtype=tl.bfloat16)
    bias = tl.load($(bias_ptr) + r[:, None] * $(0) + j[None, :], dtype=tl.bfloat16)
    bias = bias.to(tl.float32)
    y = tl.dot(x, w, bias).to(tl.bfloat16)
    tl.store($(out_ptr) + r[:, None] * $(cols) + (j)[None, :], y)
  }

def originalExecution (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (originalSource rows cols width).surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalSource,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,dot_supported,acc_supported]
  rfl
#axiomsClean originalExecution
def candidateExecution (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidateSource rows cols width).surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateSource,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,dot_supported,acc_supported]
  rfl
#axiomsClean candidateExecution

end
end VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph
