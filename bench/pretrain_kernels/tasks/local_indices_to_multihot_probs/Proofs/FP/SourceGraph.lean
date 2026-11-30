import bench.pretrain_kernels.tasks.local_muon_syrk_gram.Proofs.FP.Graph
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_indices_to_multihot_probs.Kernels
import bench.pretrain_kernels.tasks.local_indices_to_multihot_probs.IO
import Mathlib.Tactic.FinCases
import VeriTile.Triton.Float.StructuralSafetyLoops
import bench.pretrain_kernels.tasks.local_deepgemm_grouped_wgrad.Proofs.FP.SourceGraph
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Carrier := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.Carrier
abbrev value16 := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.value16
abbrev value32 := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.value32

/-- Ordered FP32 accumulation of the complete BF16 reduction axis, then one BF16 narrowing.
Every source lane occurs once, including explicit zero alternatives. -/
def sum16 {shape : TileShape} (ax : Fin shape.length) (keep : Bool)
    (xs : Values Carrier .bf16 shape) : Values Carrier .bf16 (TileShape.reduceShape shape ax keep) := by
  cases keep
  · exact fun out => value16 (FP.cast .bf16 .ieeeValue
      ((List.finRange (TileShape.axisDim shape ax)).foldl
        (fun a lane => FP.add .ieeeValue a
          (FP.cast .fp32 .ieeeValue (xs (TileShape.insertAxisIndex shape ax out lane)).1))
        (FP.Value.zero .fp32)))
  · exact fun out => value16 (FP.cast .bf16 .ieeeValue
      ((List.finRange (TileShape.axisDim shape ax)).foldl
        (fun a lane => FP.add .ieeeValue a
          (FP.cast .fp32 .ieeeValue (xs (TileShape.replaceAxisIndex shape ax out lane)).1))
        (FP.Value.zero .fp32)))

def model (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model rest
  {base with reduceSumTyped := fun p d {shape} => match d with
    | .bf16 => fun ax keep xs => some (sum16 ax keep xs)
    | d => base.reduceSumTyped p d (shape := shape)}

theorem sum_supported (rest : Algebra Carrier) {shape : TileShape}
    (ax : Fin shape.length) (keep : Bool) (xs : Values Carrier .bf16 shape) :
    (model rest).reduceSumTyped none .bf16 ax keep xs=some (sum16 ax keep xs) := rfl

#axiomsClean sum_supported
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def one16 : FP.Value .bf16 := FP.ScalarOpsLaws.one .bf16
def four16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x4080

theorem sum_four_ones (i : TileIndex [2048]) :
    sum16 (shape := [2048,4]) (1 : Fin 2) Bool.false (fun _ => value16 one16) i = value16 four16 := by
  unfold sum16
  apply congrArg value16
  change FP.cast .bf16 .ieeeValue
    ((List.finRange 4).foldl
      (fun a _ => FP.add .ieeeValue a (FP.cast .fp32 .ieeeValue one16))
      (FP.Value.zero .fp32))=four16
  decide +kernel

theorem one_ne_four : value16 one16≠value16 four16 := by decide +kernel

#axiomsClean sum_four_ones
#axiomsClean one_ne_four
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def originalSource : ComputeKernel := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.Kernels.original

def original0 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vne_ptr : RegionName := "vne"
  triton {
    r0_z = tl.arange($(512))
    r0_value = (tl.load($(input0_ptr) + ((((r0_z / $(4)) % $(128)) * $(4)) + (r0_z % $(4))), dtype=tl.int64) != (-tl.full([], $(1), dtype=tl.int64)))
    r0_value = tl.broadcast_to(r0_value, [$(512)])
    tl.store($(vne_ptr) + r0_z, r0_value)
  }

def original0Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original0.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original0,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean original0Execution

def original1 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vlt_ptr : RegionName := "vlt"
  triton {
    r1_z = tl.arange($(512))
    r1_value = (tl.load($(input0_ptr) + ((((r1_z / $(4)) % $(128)) * $(4)) + (r1_z % $(4))), dtype=tl.int64) < tl.full([], $(16), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(512)])
    tl.store($(vlt_ptr) + r1_z, r1_value)
  }

def original1Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original1.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean original1Execution

def original2 : ComputeKernel :=
  let vne_ptr : RegionName := "vne"
  let vlt_ptr : RegionName := "vlt"
  let vbitwise_and_ptr : RegionName := "vbitwise_and"
  triton {
    r2_z = tl.arange($(512))
    r2_value = (tl.load($(vne_ptr) + ((((r2_z / $(4)) % $(128)) * $(4)) + (r2_z % $(4))), dtype=tl.int1) & tl.load($(vlt_ptr) + ((((r2_z / $(4)) % $(128)) * $(4)) + (r2_z % $(4))), dtype=tl.int1))
    r2_value = tl.broadcast_to(r2_value, [$(512)])
    tl.store($(vbitwise_and_ptr) + r2_z, r2_value)
  }

def original2Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original2.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean original2Execution

def original3 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vbitwise_and_ptr : RegionName := "vbitwise_and"
  let vwhere_ptr : RegionName := "vwhere"
  triton {
    r3_z = tl.arange($(512))
    r3_value = tl.where(tl.load($(vbitwise_and_ptr) + ((((r3_z / $(4)) % $(128)) * $(4)) + (r3_z % $(4))), dtype=tl.int1), tl.load($(input0_ptr) + ((((r3_z / $(4)) % $(128)) * $(4)) + (r3_z % $(4))), dtype=tl.int64), tl.full([], $(16), dtype=tl.int64))
    r3_value = tl.broadcast_to(r3_value, [$(512)])
    tl.store($(vwhere_ptr) + r3_z, r3_value)
  }

def original3Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original3.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original3,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean original3Execution

def original4 : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vwhere_ptr : RegionName := "vwhere"
  let vscatter_1_ptr : RegionName := "vscatter_1"
  triton {
    r4_z = tl.arange($(2176))
    r4_value = tl.broadcast_to(tl.cast(0.0, tl.bfloat16), [$(2176)])
    for r4_lane in range($(4)) {
      r4_value = tl.where(tl.load($(vwhere_ptr) + ((((r4_z / $(17)) % $(128)) * $(4)) + (r4_lane % $(4))), dtype=tl.int64) == tl.cast((r4_z % $(17)), tl.int64), tl.load($(input1_ptr) + ((((r4_z / $(17)) % $(128)) * $(4)) + (r4_lane % $(4))), dtype=tl.bfloat16), r4_value)
    }
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(2176)])
    tl.store($(vscatter_1_ptr) + r4_z, r4_value)
  }



def original5 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vscatter_1_ptr : RegionName := "vscatter_1"
  triton {
    z = tl.arange($(2048))
    value = tl.load($(vscatter_1_ptr) + ((((z / $(16)) % $(128)) * $(17)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(2048)])
    tl.store($(out_ptr) + z, value)
  }

def original5Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original5.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original5,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean original5Execution

theorem original_stages : originalSource.surfaceBody =
    (original0).surfaceBody ++ ((original1).surfaceBody ++ ((original2).surfaceBody ++ ((original3).surfaceBody ++ ((original4).surfaceBody ++ ((original5).surfaceBody))))) := by rfl
#axiomsClean original_stages

def candidateSource : ComputeKernel := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.Kernels.candidate

def candidate0 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_veq_ptr : RegionName := "candidate_veq"
  triton {
    r0_z = tl.arange($(8192))
    r0_value = (tl.load($(input0_ptr) + ((((r0_z / $(64)) % $(128)) * $(4)) + ((r0_z / $(16)) % $(4))), dtype=tl.int64) == tl.cast((r0_z % $(16)), tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(8192)])
    tl.store($(candidate_veq_ptr) + r0_z, r0_value)
  }

def candidate0Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) candidate0.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate0,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean candidate0Execution

def candidate1 : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_veq_ptr : RegionName := "candidate_veq"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  triton {
    r1_z = tl.arange($(8192))
    r1_value = tl.where(tl.load($(candidate_veq_ptr) + ((((r1_z / $(64)) % $(128)) * $(64)) + (((r1_z / $(16)) % $(4)) * $(16)) + (r1_z % $(16))), dtype=tl.int1), tl.load($(input1_ptr) + ((((r1_z / $(64)) % $(128)) * $(4)) + ((r1_z / $(16)) % $(4))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(8192)])
    tl.store($(candidate_vwhere_ptr) + r1_z, r1_value)
  }

def candidate1Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) candidate1.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean candidate1Execution

def candidate2 : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r2_z = tl.arange($(2048))
    r2_lane = tl.arange($(4))
    r2_value = tl.sum(tl.load($(candidate_vwhere_ptr) + ((((r2_z[:, None] / $(16)) % $(128)) * $(64)) + (r2_lane[None, :] * $(16)) + (r2_z[:, None] % $(16))), dtype=tl.bfloat16), axis=1)
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(2048)])
    tl.store($(candidate_vsum_1_ptr) + r2_z, r2_value)
  }

def candidate2Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) candidate2.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean candidate2Execution

def candidate3 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    z = tl.arange($(2048))
    value = tl.load($(candidate_vsum_1_ptr) + ((((z / $(16)) % $(128)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(2048)])
    tl.store($(out_ptr) + z, value)
  }

def candidate3Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) candidate3.surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate3,ComputeKernel.surfaceBody,run,step,range,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,sum_supported]
  rfl
#axiomsClean candidate3Execution

theorem candidate_stages : candidateSource.surfaceBody =
    (candidate0).surfaceBody ++ ((candidate1).surfaceBody ++ ((candidate2).surfaceBody ++ ((candidate3).surfaceBody))) := by rfl
#axiomsClean candidate_stages

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def scatterPrefix := original4.surfaceBody.take 2
def scatterBody :=
  match original4.surfaceBody[2]? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []
def scatterSuffix := original4.surfaceBody.drop 3

theorem scatter_code : original4.surfaceBody=scatterPrefix ++
    ([.forRangeDyn "r4_lane" (.constNat 0) (.constNat 4) (.constNat 1) scatterBody] ++ scatterSuffix) := by rfl

structure Headers (s : State Carrier) where
  z : s.regs .nat [2176] "r4_z"=some (fun i => i.1.val)
  value : Values Carrier .bf16 [2176]
  val : s.regs .bf16 [2176] "r4_value"=some value

def prefixExecution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) scatterPrefix initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterPrefix,original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind]
  rfl

def prefix_headers (rest : Algebra Carrier) (initial : State Carrier) :
    Headers (prefixExecution rest initial).val where
  z := by simp [prefixExecution,State.setReg]
  value := ((prefixExecution rest initial).val.regs .bf16 [2176] "r4_value").getD (fun _ => default)
  val := by simp [prefixExecution,State.setReg]

def bodyExecution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (h : Headers initial)
    (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n)) :
    {final : State Carrier // run (model rest) scatterBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterBody,original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    h.z,h.val,hn,State.setReg,numeric,integralMod,integralFloorDiv,numericEq,numericLt,numericLe,natLt,natLe,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,bop]
  rfl

def body_headers (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (h : Headers initial)
    (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n)) :
    Headers (bodyExecution rest n initial h hn).val where
  z := by simp [bodyExecution,State.setReg,h.z]
  value := ((bodyExecution rest n initial h hn).val.regs .bf16 [2176] "r4_value").getD (fun _ => default)
  val := by simp [bodyExecution,State.setReg]

def body_headers_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (h : Headers initial) (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n))
    (executed : run (model rest) scatterBody initial=some final) : Headers final := by
  have same : final=(bodyExecution rest n initial h hn).val :=
    Option.some.inj (executed.symm.trans (bodyExecution rest n initial h hn).property)
  subst final
  exact body_headers rest n initial h hn

def lane_headers (initial : State Carrier) (h : Headers initial) (n : Nat) :
    Headers (initial.setReg "r4_lane" .nat [] (fun _ => n)) where
  z := by simp [State.setReg,h.z]
  value := h.value
  val := by simp [State.setReg,h.val]

theorem lane_reg (initial : State Carrier) (n : Nat) :
    (initial.setReg "r4_lane" .nat [] (fun _ => n)).regs .nat [] "r4_lane"=some (fun _ => n) := by
  simp [State.setReg]

def suffixExecution (rest : Algebra Carrier) (initial : State Carrier) (h : Headers initial) :
    {final : State Carrier // run (model rest) scatterSuffix initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterSuffix,original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    h.z,h.val,State.setReg,numeric,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    Option.bind,bop,store,State.scatter_regs]
  rfl

#axiomsClean scatter_code
#axiomsClean prefixExecution
#axiomsClean prefix_headers
#axiomsClean bodyExecution
#axiomsClean body_headers
#axiomsClean body_headers_run
#axiomsClean lane_headers
#axiomsClean lane_reg
#axiomsClean suffixExecution
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def prefix_headers_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) scatterPrefix initial=some final) : Headers final := by
  have same : final=(prefixExecution rest initial).val :=
    Option.some.inj (executed.symm.trans (prefixExecution rest initial).property)
  subst final
  exact prefix_headers rest initial

structure ScatterTrace (rest : Algebra Carrier) (initial : State Carrier) where
  p : State Carrier
  hp : run (model rest) scatterPrefix initial=some p
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  h0 : run (model rest) scatterBody (p.setReg "r4_lane" .nat [] (fun _ => 0))=some s0
  h1 : run (model rest) scatterBody (s0.setReg "r4_lane" .nat [] (fun _ => 1))=some s1
  h2 : run (model rest) scatterBody (s1.setReg "r4_lane" .nat [] (fun _ => 2))=some s2
  h3 : run (model rest) scatterBody (s2.setReg "r4_lane" .nat [] (fun _ => 3))=some s3

def scatterTrace (rest : Algebra Carrier) (initial : State Carrier) : ScatterTrace rest initial := by
  obtain ⟨p,hp⟩ := prefixExecution rest initial
  have hi : Headers p := prefix_headers_run rest initial p hp
  let a0 := p.setReg "r4_lane" .nat [] (fun _ => 0)
  have ia0 : Headers a0 := lane_headers p hi 0
  have la0 : a0.regs .nat [] "r4_lane"=some (fun _ => 0) := lane_reg p 0
  obtain ⟨s0,h0⟩ := bodyExecution rest 0 a0 ia0 la0
  have hi0 := body_headers_run rest 0 a0 s0 ia0 la0 h0
  let a1 := s0.setReg "r4_lane" .nat [] (fun _ => 1)
  have ia1 : Headers a1 := lane_headers s0 hi0 1
  have la1 : a1.regs .nat [] "r4_lane"=some (fun _ => 1) := lane_reg s0 1
  obtain ⟨s1,h1⟩ := bodyExecution rest 1 a1 ia1 la1
  have hi1 := body_headers_run rest 1 a1 s1 ia1 la1 h1
  let a2 := s1.setReg "r4_lane" .nat [] (fun _ => 2)
  have ia2 : Headers a2 := lane_headers s1 hi1 2
  have la2 : a2.regs .nat [] "r4_lane"=some (fun _ => 2) := lane_reg s1 2
  obtain ⟨s2,h2⟩ := bodyExecution rest 2 a2 ia2 la2
  have hi2 := body_headers_run rest 2 a2 s2 ia2 la2 h2
  let a3 := s2.setReg "r4_lane" .nat [] (fun _ => 3)
  have ia3 : Headers a3 := lane_headers s2 hi2 3
  have la3 : a3.regs .nat [] "r4_lane"=some (fun _ => 3) := lane_reg s2 3
  obtain ⟨s3,h3⟩ := bodyExecution rest 3 a3 ia3 la3
  have hi3 := body_headers_run rest 3 a3 s3 ia3 la3 h3
  exact ⟨p,hp,s0,s1,s2,s3,h0,h1,h2,h3⟩

def scatter_trace_headers (rest : Algebra Carrier) (initial : State Carrier)
    (t : ScatterTrace rest initial) : Headers t.s3 := by
  have hi : Headers t.p := prefix_headers_run rest initial t.p t.hp
  have hi0 := body_headers_run rest 0 (t.p.setReg "r4_lane" .nat [] (fun _ => 0)) t.s0 (lane_headers t.p hi 0) (lane_reg t.p 0) t.h0
  have hi1 := body_headers_run rest 1 (t.s0.setReg "r4_lane" .nat [] (fun _ => 1)) t.s1 (lane_headers t.s0 hi0 1) (lane_reg t.s0 1) t.h1
  have hi2 := body_headers_run rest 2 (t.s1.setReg "r4_lane" .nat [] (fun _ => 2)) t.s2 (lane_headers t.s1 hi1 2) (lane_reg t.s1 2) t.h2
  have hi3 := body_headers_run rest 3 (t.s2.setReg "r4_lane" .nat [] (fun _ => 3)) t.s3 (lane_headers t.s2 hi2 3) (lane_reg t.s2 3) t.h3
  exact hi3

theorem scatter_range_run (rest : Algebra Carrier) (initial : State Carrier) (t : ScatterTrace rest initial) :
    run (model rest) (scatterPrefix ++ [.forRangeDyn "r4_lane" (.constNat 0) (.constNat 4) (.constNat 1) scatterBody]) initial=some t.s3 := by
  rw [run_append,t.hp]
  simp only [Option.bind_some]
  suffices hrange : range (model rest) "r4_lane" 0 4 1 scatterBody t.p=some t.s3 by
    simpa only [run,step,evalOp_unfold,Bind.bind,Option.bind,hrange]
  rw [range]
  simp only [show ¬(1 : Nat)=0 by decide,show (0 : Nat)<4 by decide,ite_false,ite_true]
  rw [t.h0]
  simp only [Bind.bind,Option.bind]
  rw [range]
  simp only [show ¬(1 : Nat)=0 by decide,show (0+1 : Nat)<4 by decide,ite_false,ite_true]
  rw [t.h1]
  simp only [Bind.bind,Option.bind]
  rw [range]
  simp only [show ¬(1 : Nat)=0 by decide,show (0+1+1 : Nat)<4 by decide,ite_false,ite_true]
  rw [t.h2]
  simp only [Bind.bind,Option.bind]
  rw [range]
  simp only [show ¬(1 : Nat)=0 by decide,show (0+1+1+1 : Nat)<4 by decide,ite_false,ite_true]
  rw [t.h3]
  simp only [Bind.bind,Option.bind]
  rw [range]
  simp

def original4Execution (rest : Algebra Carrier) (initial : State Carrier) :
    {final : State Carrier // run (model rest) original4.surfaceBody initial=some final} := by
  let t := scatterTrace rest initial
  obtain ⟨final,executed⟩ := suffixExecution rest t.s3 (scatter_trace_headers rest initial t)
  refine ⟨final,?_⟩
  rw [scatter_code,←List.append_assoc,run_append,scatter_range_run rest initial t]
  simp only [Option.bind_some]
  exact executed

#axiomsClean prefix_headers_run
#axiomsClean scatterTrace
#axiomsClean scatter_trace_headers
#axiomsClean scatter_range_run
#axiomsClean original4Execution
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure OriginalTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  s5 : State Carrier
  h0 : run (model rest) original0.surfaceBody initial=some s0
  h1 : run (model rest) original1.surfaceBody s0=some s1
  h2 : run (model rest) original2.surfaceBody s1=some s2
  h3 : run (model rest) original3.surfaceBody s2=some s3
  h4 : run (model rest) original4.surfaceBody s3=some s4
  h5 : run (model rest) original5.surfaceBody s4=some s5

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest initial
  obtain ⟨s1,h1⟩ := original1Execution rest s0
  obtain ⟨s2,h2⟩ := original2Execution rest s1
  obtain ⟨s3,h3⟩ := original3Execution rest s2
  obtain ⟨s4,h4⟩ := original4Execution rest s3
  obtain ⟨s5,h5⟩ := original5Execution rest s4
  exact ⟨s0,s1,s2,s3,s4,s5,h0,h1,h2,h3,h4,h5⟩

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : OriginalTrace rest initial) :
    run (model rest) originalSource.surfaceBody initial=some t.s5 := by
  rw [original_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  rw [run_append,t.h3]
  simp only [Option.bind_some]
  rw [run_append,t.h4]
  simp only [Option.bind_some]
  exact t.h5
#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  h0 : run (model rest) candidate0.surfaceBody initial=some s0
  h1 : run (model rest) candidate1.surfaceBody s0=some s1
  h2 : run (model rest) candidate2.surfaceBody s1=some s2
  h3 : run (model rest) candidate3.surfaceBody s2=some s3

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution rest initial
  obtain ⟨s1,h1⟩ := candidate1Execution rest s0
  obtain ⟨s2,h2⟩ := candidate2Execution rest s1
  obtain ⟨s3,h3⟩ := candidate3Execution rest s2
  exact ⟨s0,s1,s2,s3,h0,h1,h2,h3⟩

theorem candidate_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : CandidateTrace rest initial) :
    run (model rest) candidateSource.surfaceBody initial=some t.s3 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  exact t.h3
#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def index (rows cols z : Nat) := (z/cols%rows)*cols+z%cols
theorem index_eq (rows cols : Nat) (pc : 0<cols) (i : Fin (rows*cols)) :
    index rows cols i.val=i.val := by
  have h : i.val/cols<rows := (Nat.div_lt_iff_lt_mul pc).2 i.isLt
  simp only [index,Nat.mod_eq_of_lt h]
  simpa only [Nat.mul_comm] using Nat.div_add_mod i.val cols

theorem cast_same (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) (a : Carrier) :
    (model rest).cast p d d a=a :=
  VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.cast_same rest p d a

def zeroValue (rest : Algebra Carrier) := ofFloat .bf16 ((model rest).cast none .real .bf16 ((model rest).literal none .real 0.0))

theorem original0_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 512) :
    (original0Execution rest initial).val.mem "vne" i.val=Cell.mk .bool (!(decide ((Cell.read .int (initial.mem "input0" (index 128 4 i.val)))=(-1 : Int)))) := by
  simp only [original0Execution]
  rw [dense_at 512 "vne" _ _ i.val i.isLt]
  try simp only [index,ofFloat,toFloat,cast_same,zeroValue,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try rfl
#axiomsClean original0_at

theorem original0_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original0.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vne" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original0Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest initial).property)
  rw [same]
  simp only [original0Execution]
  exact dense_frame 512 "vne" _ _ q offset outside
#axiomsClean original0_frame_run

theorem original1_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 512) :
    (original1Execution rest initial).val.mem "vlt" i.val=Cell.mk .bool (decide ((Cell.read .int (initial.mem "input0" (index 128 4 i.val)))<(16 : Int))) := by
  simp only [original1Execution]
  rw [dense_at 512 "vlt" _ _ i.val i.isLt]
  try simp only [index,ofFloat,toFloat,cast_same,zeroValue,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try rfl
#axiomsClean original1_at

theorem original1_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original1.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlt" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original1Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest initial).property)
  rw [same]
  simp only [original1Execution]
  exact dense_frame 512 "vlt" _ _ q offset outside
#axiomsClean original1_frame_run

theorem original2_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 512) :
    (original2Execution rest initial).val.mem "vbitwise_and" i.val=Cell.mk .bool ((Cell.read .bool (initial.mem "vne" (index 128 4 i.val))) && (Cell.read .bool (initial.mem "vlt" (index 128 4 i.val)))) := by
  simp only [original2Execution]
  rw [dense_at 512 "vbitwise_and" _ _ i.val i.isLt]
  try simp only [index,ofFloat,toFloat,cast_same,zeroValue,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try rfl
#axiomsClean original2_at

theorem original2_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original2.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vbitwise_and" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original2Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest initial).property)
  rw [same]
  simp only [original2Execution]
  exact dense_frame 512 "vbitwise_and" _ _ q offset outside
#axiomsClean original2_frame_run

theorem original3_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 512) :
    (original3Execution rest initial).val.mem "vwhere" i.val=Cell.mk .int (if (Cell.read .bool (initial.mem "vbitwise_and" (index 128 4 i.val))) then (Cell.read .int (initial.mem "input0" (index 128 4 i.val))) else 16) := by
  simp only [original3Execution]
  rw [dense_at 512 "vwhere" _ _ i.val i.isLt]
  try simp only [index,ofFloat,toFloat,cast_same,zeroValue,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try rfl
#axiomsClean original3_at

theorem original3_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original3.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vwhere" ∨ 512≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original3Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest initial).property)
  rw [same]
  simp only [original3Execution]
  exact dense_frame 512 "vwhere" _ _ q offset outside
#axiomsClean original3_frame_run

theorem original5_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 2048) :
    (original5Execution rest initial).val.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vscatter_1" (i.val/16%128*17+i.val%16)))) := by
  simp only [original5Execution]
  rw [dense_at 2048 "out" _ _ i.val i.isLt]
  try simp only [index,ofFloat,toFloat,cast_same,zeroValue,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try rfl
#axiomsClean original5_at

theorem original5_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original5.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ 2048≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(original5Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest initial).property)
  rw [same]
  simp only [original5Execution]
  exact dense_frame 2048 "out" _ _ q offset outside
#axiomsClean original5_frame_run

theorem candidate0_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 8192) :
    (candidate0Execution rest initial).val.mem "candidate_veq" i.val=Cell.mk .bool (decide ((Cell.read .int (initial.mem "input0" (i.val/64%128*4+i.val/16%4)))=(i.val%16 : Nat))) := by
  simp only [candidate0Execution]
  rw [dense_at 8192 "candidate_veq" _ _ i.val i.isLt]
  try simp only [index,ofFloat,toFloat,cast_same,zeroValue,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try rfl
#axiomsClean candidate0_at

theorem candidate0_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate0.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_veq" ∨ 8192≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate0Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest initial).property)
  rw [same]
  simp only [candidate0Execution]
  exact dense_frame 8192 "candidate_veq" _ _ q offset outside
#axiomsClean candidate0_frame_run

theorem candidate1_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 8192) :
    (candidate1Execution rest initial).val.mem "candidate_vwhere" i.val=Cell.mk .bf16 (if (Cell.read .bool (initial.mem "candidate_veq" (i.val/64%128*64+i.val/16%4*16+i.val%16))) then (Cell.read .bf16 (initial.mem "input1" (i.val/64%128*4+i.val/16%4))) else zeroValue rest) := by
  simp only [candidate1Execution]
  rw [dense_at 8192 "candidate_vwhere" _ _ i.val i.isLt]
  try simp only [index,ofFloat,toFloat,cast_same,zeroValue,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try rfl
#axiomsClean candidate1_at

theorem candidate1_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate1.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vwhere" ∨ 8192≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate1Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest initial).property)
  rw [same]
  simp only [candidate1Execution]
  exact dense_frame 8192 "candidate_vwhere" _ _ q offset outside
#axiomsClean candidate1_frame_run

theorem candidate2_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 2048) :
    (candidate2Execution rest initial).val.mem "candidate_vsum_1" i.val=Cell.mk .bf16 (sum16 (shape := [2048,4]) (1 : Fin 2) Bool.false (fun j => (Cell.read .bf16 (initial.mem "candidate_vwhere" (j.1.val/16%128*64+j.2.1.val*16+j.1.val%16)))) (i,PUnit.unit)) := by
  simp only [candidate2Execution]
  rw [dense_at 2048 "candidate_vsum_1" _ _ i.val i.isLt]
  try simp only [index,ofFloat,toFloat,cast_same,zeroValue,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try rfl
#axiomsClean candidate2_at

theorem candidate2_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate2.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsum_1" ∨ 2048≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate2Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest initial).property)
  rw [same]
  simp only [candidate2Execution]
  exact dense_frame 2048 "candidate_vsum_1" _ _ q offset outside
#axiomsClean candidate2_frame_run

theorem candidate3_at (rest : Algebra Carrier) (initial : State Carrier) (i : Fin 2048) :
    (candidate3Execution rest initial).val.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vsum_1" (index 128 16 i.val)))) := by
  simp only [candidate3Execution]
  rw [dense_at 2048 "out" _ _ i.val i.isLt]
  try simp only [index,ofFloat,toFloat,cast_same,zeroValue,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    bop,integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  try rfl
#axiomsClean candidate3_at

theorem candidate3_frame_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate3.surfaceBody initial=some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ 2048≤offset) :
    final.mem q offset=initial.mem q offset := by
  have same : final=(candidate3Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest initial).property)
  rw [same]
  simp only [candidate3Execution]
  exact dense_frame 2048 "out" _ _ q offset outside
#axiomsClean candidate3_frame_run

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem original0_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original0.surfaceBody initial=some final) (i : Fin 512) :
    final.mem "vne" i.val=Cell.mk .bool (!(decide ((Cell.read .int (initial.mem "input0" (index 128 4 i.val)))=(-1 : Int)))) := by
  have same : final=(original0Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest initial).property)
  rw [same]
  exact original0_at rest initial i
#axiomsClean original0_at_run

theorem original1_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original1.surfaceBody initial=some final) (i : Fin 512) :
    final.mem "vlt" i.val=Cell.mk .bool (decide ((Cell.read .int (initial.mem "input0" (index 128 4 i.val)))<(16 : Int))) := by
  have same : final=(original1Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest initial).property)
  rw [same]
  exact original1_at rest initial i
#axiomsClean original1_at_run

theorem original2_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original2.surfaceBody initial=some final) (i : Fin 512) :
    final.mem "vbitwise_and" i.val=Cell.mk .bool ((Cell.read .bool (initial.mem "vne" (index 128 4 i.val))) && (Cell.read .bool (initial.mem "vlt" (index 128 4 i.val)))) := by
  have same : final=(original2Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest initial).property)
  rw [same]
  exact original2_at rest initial i
#axiomsClean original2_at_run

theorem original3_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original3.surfaceBody initial=some final) (i : Fin 512) :
    final.mem "vwhere" i.val=Cell.mk .int (if (Cell.read .bool (initial.mem "vbitwise_and" (index 128 4 i.val))) then (Cell.read .int (initial.mem "input0" (index 128 4 i.val))) else 16) := by
  have same : final=(original3Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest initial).property)
  rw [same]
  exact original3_at rest initial i
#axiomsClean original3_at_run

theorem original5_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) original5.surfaceBody initial=some final) (i : Fin 2048) :
    final.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vscatter_1" (i.val/16%128*17+i.val%16)))) := by
  have same : final=(original5Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest initial).property)
  rw [same]
  exact original5_at rest initial i
#axiomsClean original5_at_run

theorem candidate0_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate0.surfaceBody initial=some final) (i : Fin 8192) :
    final.mem "candidate_veq" i.val=Cell.mk .bool (decide ((Cell.read .int (initial.mem "input0" (i.val/64%128*4+i.val/16%4)))=(i.val%16 : Nat))) := by
  have same : final=(candidate0Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest initial).property)
  rw [same]
  exact candidate0_at rest initial i
#axiomsClean candidate0_at_run

theorem candidate1_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate1.surfaceBody initial=some final) (i : Fin 8192) :
    final.mem "candidate_vwhere" i.val=Cell.mk .bf16 (if (Cell.read .bool (initial.mem "candidate_veq" (i.val/64%128*64+i.val/16%4*16+i.val%16))) then (Cell.read .bf16 (initial.mem "input1" (i.val/64%128*4+i.val/16%4))) else zeroValue rest) := by
  have same : final=(candidate1Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest initial).property)
  rw [same]
  exact candidate1_at rest initial i
#axiomsClean candidate1_at_run

theorem candidate2_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate2.surfaceBody initial=some final) (i : Fin 2048) :
    final.mem "candidate_vsum_1" i.val=Cell.mk .bf16 (sum16 (shape := [2048,4]) (1 : Fin 2) Bool.false (fun j => (Cell.read .bf16 (initial.mem "candidate_vwhere" (j.1.val/16%128*64+j.2.1.val*16+j.1.val%16)))) (i,PUnit.unit)) := by
  have same : final=(candidate2Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest initial).property)
  rw [same]
  exact candidate2_at rest initial i
#axiomsClean candidate2_at_run

theorem candidate3_at_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) candidate3.surfaceBody initial=some final) (i : Fin 2048) :
    final.mem "out" i.val=Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vsum_1" (index 128 16 i.val)))) := by
  have same : final=(candidate3Execution rest initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest initial).property)
  rw [same]
  exact candidate3_at rest initial i
#axiomsClean candidate3_at_run

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def regValue (s : State Carrier) (i : Fin 2176) :=
  ((s.regs .bf16 [2176] "r4_value").getD (fun _ => default)) (i,PUnit.unit)

theorem prefix_mem_run (rest : Algebra Carrier) (initial final : State Carrier)
    (executed : run (model rest) scatterPrefix initial=some final) : final.mem=initial.mem := by
  have same : final=(prefixExecution rest initial).val :=
    Option.some.inj (executed.symm.trans (prefixExecution rest initial).property)
  rw [same]
  rfl

theorem body_mem_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (h : Headers initial) (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n))
    (executed : run (model rest) scatterBody initial=some final) : final.mem=initial.mem := by
  have same : final=(bodyExecution rest n initial h hn).val :=
    Option.some.inj (executed.symm.trans (bodyExecution rest n initial h hn).property)
  rw [same]
  rfl

theorem body_value_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (h : Headers initial) (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n))
    (executed : run (model rest) scatterBody initial=some final) (i : Fin 2176) :
    regValue final i =
      if decide (Cell.read .int (initial.mem "vwhere" (i.val/17%128*4+n%4)) = (i.val%17 : Nat)) then
        Cell.read .bf16 (initial.mem "input1" (i.val/17%128*4+n%4)) else regValue initial i := by
  have same : final=(bodyExecution rest n initial h hn).val :=
    Option.some.inj (executed.symm.trans (bodyExecution rest n initial h hn).property)
  rw [same]
  simp only [bodyExecution,regValue,State.setReg,h.val]
  try simp only [ofFloat,toFloat,numeric,numericEq,integralMod,integralFloorDiv,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,id_eq]
  simp only [ite_true,dite_true,Option.getD_some,decide_eq_true_eq,Int.natCast_emod]
  rfl

theorem scatter_trace_mem (rest : Algebra Carrier) (initial : State Carrier) (t : ScatterTrace rest initial) :
    t.s3.mem=initial.mem := by
  have hi : Headers t.p := prefix_headers_run rest initial t.p t.hp
  have i0 := lane_headers t.p hi 0
  have l0 := lane_reg t.p 0
  have h0 := body_headers_run rest 0 _ _ i0 l0 t.h0
  have m0 := body_mem_run rest 0 _ _ i0 l0 t.h0
  have i1 := lane_headers t.s0 h0 1
  have l1 := lane_reg t.s0 1
  have h1 := body_headers_run rest 1 _ _ i1 l1 t.h1
  have m1 := body_mem_run rest 1 _ _ i1 l1 t.h1
  have i2 := lane_headers t.s1 h1 2
  have l2 := lane_reg t.s1 2
  have h2 := body_headers_run rest 2 _ _ i2 l2 t.h2
  have m2 := body_mem_run rest 2 _ _ i2 l2 t.h2
  have i3 := lane_headers t.s2 h2 3
  have l3 := lane_reg t.s2 3
  have m3 := body_mem_run rest 3 _ _ i3 l3 t.h3
  simpa only [State.setReg] using m3.trans (m2.trans (m1.trans (m0.trans (prefix_mem_run rest initial t.p t.hp))))

theorem suffix_at (rest : Algebra Carrier) (initial : State Carrier) (h : Headers initial) (i : Fin 2176) :
    (suffixExecution rest initial h).val.mem "vscatter_1" i.val=Cell.mk .bf16 (regValue initial i) := by
  simp only [suffixExecution]
  rw [dense_at 2176 "vscatter_1" _ _ i.val i.isLt]
  simp only [regValue,h.val,Option.getD_some,ofFloat,toFloat,id_eq]
  exact congrArg (Cell.mk .bf16)
    (VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.cast_same rest none .bf16 _)

#axiomsClean prefix_mem_run
#axiomsClean body_mem_run
#axiomsClean body_value_at_run
#axiomsClean scatter_trace_mem
#axiomsClean suffix_at
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def scatter_headers_before_last (rest : Algebra Carrier) (initial : State Carrier)
    (t : ScatterTrace rest initial) : Headers t.s2 := by
  have hi : Headers t.p := prefix_headers_run rest initial t.p t.hp
  have h0 := body_headers_run rest 0 _ _ (lane_headers t.p hi 0) (lane_reg t.p 0) t.h0
  have h1 := body_headers_run rest 1 _ _ (lane_headers t.s0 h0 1) (lane_reg t.s0 1) t.h1
  exact body_headers_run rest 2 _ _ (lane_headers t.s1 h1 2) (lane_reg t.s1 2) t.h2

theorem scatter_output_zero (rest : Algebra Carrier) (initial final : State Carrier)
    (indices : ∀ i : Fin 512, Cell.read .int (initial.mem "vwhere" i.val)=0)
    (weights : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 one16)
    (executed : run (model rest) original4.surfaceBody initial=some final) :
    final.mem "vscatter_1" 0=Cell.mk .bf16 (value16 one16) := by
  obtain ⟨t⟩ : Nonempty (ScatterTrace rest initial) := ⟨scatterTrace rest initial⟩
  have hi := scatter_headers_before_last rest initial t
  have ha := lane_headers t.s2 hi 3
  have hl := lane_reg t.s2 3
  have m3 := body_mem_run rest 3 _ _ ha hl t.h3
  change t.s3.mem=t.s2.mem at m3
  have m2 : t.s2.mem=initial.mem := m3.symm.trans (scatter_trace_mem rest initial t)
  have last := body_value_at_run rest 3 _ _ ha hl t.h3 (0 : Fin 2176)
  change regValue t.s3 0 =
    (if decide (Cell.read .int (t.s2.mem "vwhere" 3)=(0 : Int)) then
      Cell.read .bf16 (t.s2.mem "input1" 3) else
      regValue (t.s2.setReg "r4_lane" .nat [] (fun _ => 3)) 0) at last
  rw [m2,indices ⟨3,by decide⟩,weights 3] at last
  simp only [decide_true,ite_true] at last
  let expected := (suffixExecution rest t.s3 (scatter_trace_headers rest initial t)).val
  have ran : run (model rest) original4.surfaceBody initial=some expected := by
    rw [scatter_code,←List.append_assoc,run_append,scatter_range_run rest initial t]
    simp only [Option.bind_some]
    exact (suffixExecution rest t.s3 (scatter_trace_headers rest initial t)).property
  have same : final=expected := Option.some.inj (executed.symm.trans ran)
  rw [same]
  change (suffixExecution rest t.s3 (scatter_trace_headers rest initial t)).val.mem "vscatter_1" 0=Cell.mk .bf16 (value16 one16)
  exact (suffix_at rest t.s3 (scatter_trace_headers rest initial t) (0 : Fin 2176)).trans
    (congrArg (Cell.mk .bf16) last)

#axiomsClean scatter_headers_before_last
#axiomsClean scatter_output_zero
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem sum16_four_row {n : Nat} (xs : Values Carrier .bf16 [n,4]) (i : Fin n) :
    sum16 (shape := [n,4]) (1 : Fin 2) Bool.false xs (i,PUnit.unit) =
      value16 (FP.cast .bf16 .ieeeValue
        ((List.finRange 4).foldl
          (fun a k => FP.add .ieeeValue a (FP.cast .fp32 .ieeeValue (xs (i,k,PUnit.unit)).1))
          (FP.Value.zero .fp32))) := by rfl

theorem sum16_four_ones_at {n : Nat} (xs : Values Carrier .bf16 [n,4]) (i : Fin n)
    (h : ∀ k : Fin 4, xs (i,k,PUnit.unit)=value16 one16) :
    sum16 (shape := [n,4]) (1 : Fin 2) Bool.false xs (i,PUnit.unit)=value16 four16 := by
  rw [sum16_four_row]
  simp only [h]
  apply congrArg value16
  change FP.cast .bf16 .ieeeValue
    ((List.finRange 4).foldl
      (fun a _ => FP.add .ieeeValue a (FP.cast .fp32 .ieeeValue one16))
      (FP.Value.zero .fp32))=four16
  decide +kernel

#axiomsClean sum16_four_row
#axiomsClean sum16_four_ones_at
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem original_prefix_frame (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"vne") (h1 : q≠"vlt") (h2 : q≠"vbitwise_and") (h3 : q≠"vwhere") :
    o.s3.mem q offset=initial.mem q offset := by
  rw [original3_frame_run rest o.s2 o.s3 o.h3 q offset (Or.inl h3),
    original2_frame_run rest o.s1 o.s2 o.h2 q offset (Or.inl h2),
    original1_frame_run rest o.s0 o.s1 o.h1 q offset (Or.inl h1),
    original0_frame_run rest initial o.s0 o.h0 q offset (Or.inl h0)]

theorem original_mask_true (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (o : OriginalTrace rest initial) (i : Fin 512) :
    o.s2.mem "vbitwise_and" i.val=Cell.mk .bool Bool.true := by
  rw [original2_at_run rest o.s1 o.s2 o.h2 i]
  simp only [index_eq 128 4 (by decide) i]
  rw [original1_frame_run rest o.s0 o.s1 o.h1 "vne" i.val (Or.inl (by decide)),
    original0_at_run rest initial o.s0 o.h0 i,
    original1_at_run rest o.s0 o.s1 o.h1 i]
  simp only [Cell.read_same,index_eq 128 4 (by decide) i]
  rw [original0_frame_run rest initial o.s0 o.h0 "input0" i.val (Or.inl (by decide))]
  simp [data0]

theorem original_where_zero (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (o : OriginalTrace rest initial) (i : Fin 512) :
    o.s3.mem "vwhere" i.val=Cell.mk .int 0 := by
  rw [original3_at_run rest o.s2 o.s3 o.h3 i]
  simp only [index_eq 128 4 (by decide) i]
  rw [original_mask_true rest initial data0 o i]
  simp only [Cell.read_same,ite_true]
  rw [original2_frame_run rest o.s1 o.s2 o.h2 "input0" i.val (Or.inl (by decide)),
    original1_frame_run rest o.s0 o.s1 o.h1 "input0" i.val (Or.inl (by decide)),
    original0_frame_run rest initial o.s0 o.h0 "input0" i.val (Or.inl (by decide)),data0]

theorem original_output (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 one16)
    (o : OriginalTrace rest initial) : o.s5.mem "out" 0=Cell.mk .bf16 (value16 one16) := by
  have outputAt := original5_at_run rest o.s4 o.s5 o.h5 (0 : Fin 2048)
  simp only [Fin.val_zero] at outputAt
  rw [outputAt]
  have hz : ∀ i : Fin 512, Cell.read .int (o.s3.mem "vwhere" i.val)=0 := by
    intro i
    rw [original_where_zero rest initial data0 o i]
    rfl
  have hw : ∀ k, Cell.read .bf16 (o.s3.mem "input1" k)=value16 one16 := by
    intro k
    rw [original_prefix_frame rest initial o "input1" k (by decide) (by decide) (by decide) (by decide)]
    exact data1 k
  change Cell.mk .bf16 (Cell.read .bf16 (o.s4.mem "vscatter_1" 0))=Cell.mk .bf16 (value16 one16)
  rw [scatter_output_zero rest o.s3 o.s4 hz hw o.h4]
  rfl

theorem three_index (i : Fin 8192) :
    i.val/64%128*64+i.val/16%4*16+i.val%16=i.val := by
  have h := i.isLt
  omega

theorem candidate_selected (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 one16)
    (c : CandidateTrace rest initial) (i : Fin 8192) (col0 : i.val%16=0) :
    c.s1.mem "candidate_vwhere" i.val=Cell.mk .bf16 (value16 one16) := by
  rw [candidate1_at_run rest c.s0 c.s1 c.h1 i,three_index i,
    candidate0_at_run rest initial c.s0 c.h0 i]
  simp only [Cell.read_same,data0,col0,Int.natCast_zero,decide_true,ite_true]
  rw [candidate0_frame_run rest initial c.s0 c.h0 "input1" _ (Or.inl (by decide)),data1]

theorem candidate_sum_zero (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 one16)
    (c : CandidateTrace rest initial) : c.s2.mem "candidate_vsum_1" 0=Cell.mk .bf16 (value16 four16) := by
  have outputAt := candidate2_at_run rest c.s1 c.s2 c.h2 (0 : Fin 2048)
  simp only [Fin.val_zero] at outputAt
  rw [outputAt]
  apply congrArg (Cell.mk .bf16)
  refine sum16_four_ones_at _ (0 : Fin 2048) ?_
  intro k
  simp only [Fin.val_zero,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  change Cell.read .bf16 (c.s1.mem "candidate_vwhere" (k.val*16))=value16 one16
  have hb : k.val*16<8192 := by have h:=k.isLt;omega
  rw [candidate_selected rest initial data0 data1 c ⟨k.val*16,hb⟩ (by simp)]
  rfl

theorem candidate_output (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .int (initial.mem "input0" k)=0)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=value16 one16)
    (c : CandidateTrace rest initial) : c.s3.mem "out" 0=Cell.mk .bf16 (value16 four16) := by
  have outputAt := candidate3_at_run rest c.s2 c.s3 c.h3 (0 : Fin 2048)
  simp only [Fin.val_zero] at outputAt
  rw [outputAt]
  change Cell.mk .bf16 (Cell.read .bf16 (c.s2.mem "candidate_vsum_1" 0))=Cell.mk .bf16 (value16 four16)
  rw [candidate_sum_zero rest initial data0 data1 c]
  rfl

#axiomsClean original_prefix_frame
#axiomsClean original_mask_true
#axiomsClean original_where_zero
#axiomsClean original_output
#axiomsClean three_index
#axiomsClean candidate_selected
#axiomsClean candidate_sum_zero
#axiomsClean candidate_output
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.admissible α

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun _ => (0 : Int)
  · exact fun _ => value16 one16

def witnessState : State Carrier where
  mem := fun region _ => if region="input0" then Cell.mk .int 0 else Cell.mk .bf16 (value16 one16)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def witnessBounds (region : RegionName) : Nat :=
  if region ∈ (io Carrier).buffers then 8192 else 0

theorem witness_admissible : admissible witnessVals := by trivial

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro region outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "input0"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "input0" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "input1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "input1" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity
  · intro o j active
    fin_cases o
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j < witnessBounds "out"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<2048 := j.1.isLt
      have capacity : 2048≤witnessBounds "out" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity
  · intro k j active
    fin_cases k
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "vne"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "vne" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "vlt"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "vlt" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "vbitwise_and"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "vbitwise_and" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [512] at j
      change TileShape.linearIndex [512] j < witnessBounds "vwhere"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<512 := j.1.isLt
      have capacity : 512≤witnessBounds "vwhere" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [2176] at j
      change TileShape.linearIndex [2176] j < witnessBounds "vscatter_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<2176 := j.1.isLt
      have capacity : 2176≤witnessBounds "vscatter_1" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j < witnessBounds "candidate_veq"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<8192 := j.1.isLt
      have capacity : 8192≤witnessBounds "candidate_veq" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [8192] at j
      change TileShape.linearIndex [8192] j < witnessBounds "candidate_vwhere"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<8192 := j.1.isLt
      have capacity : 8192≤witnessBounds "candidate_vwhere" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity
    · change TileIndex [2048] at j
      change TileShape.linearIndex [2048] j < witnessBounds "candidate_vsum_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : j.1.val<2048 := j.1.isLt
      have capacity : 2048≤witnessBounds "candidate_vsum_1" := by
        norm_num [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core]
      exact bound.trans_le capacity

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i <;> rfl

theorem output_distinct : Cell.mk .bf16 (value16 one16)≠Cell.mk .bf16 (value16 four16) := by
  intro same
  have words := congrArg (fun c : Cell Carrier => Cell.read .bf16 c) same
  simp only [Cell.read_same] at words
  exact one_ne_four words

#axiomsClean witness_admissible
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean output_distinct
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def Capacity (bounds : RegionName → Nat) : Prop :=
  ∀ q ∈ (io Carrier).buffers,8192≤bounds q

theorem witness_capacity : Capacity witnessBounds := by
  intro q mem
  simp only [witnessBounds,if_pos mem,le_refl]

theorem original0_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original0.surfaceBody initial := by
  have h0 : 8192≤bounds "input0" := wide "input0" (by decide)
  have h1 : 8192≤bounds "vne" := wide "vne" (by decide)
  simp [original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h1)
#axiomsClean original0_safe

theorem original1_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original1.surfaceBody initial := by
  have h0 : 8192≤bounds "input0" := wide "input0" (by decide)
  have h1 : 8192≤bounds "vlt" := wide "vlt" (by decide)
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h1)
#axiomsClean original1_safe

theorem original2_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original2.surfaceBody initial := by
  have h0 : 8192≤bounds "vne" := wide "vne" (by decide)
  have h1 : 8192≤bounds "vlt" := wide "vlt" (by decide)
  have h2 : 8192≤bounds "vbitwise_and" := wide "vbitwise_and" (by decide)
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h1)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h2)
#axiomsClean original2_safe

theorem original3_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original3.surfaceBody initial := by
  have h0 : 8192≤bounds "vbitwise_and" := wide "vbitwise_and" (by decide)
  have h1 : 8192≤bounds "input0" := wide "input0" (by decide)
  have h2 : 8192≤bounds "vwhere" := wide "vwhere" (by decide)
  simp [original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/4) i.val (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h1)
  · intro i
    exact i.isLt.trans_le ((by decide : 512≤8192).trans h2)
#axiomsClean original3_safe

theorem original5_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds original5.surfaceBody initial := by
  have h0 : 8192≤bounds "vscatter_1" := wide "vscatter_1" (by decide)
  have h1 : 8192≤bounds "out" := wide "out" (by decide)
  simp [original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have whole := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 17 (i.val/16) (i.val%16) (by decide) (by decide)
    rw [Nat.mod_eq_of_lt ((Nat.mod_lt i.val (by decide : 0<16)).trans (by decide : 16<17))] at whole
    exact (whole).trans_le ((by decide : 2176≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 2048≤8192).trans h1)
#axiomsClean original5_safe

theorem candidate0_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate0.surfaceBody initial := by
  have h0 : 8192≤bounds "input0" := wide "input0" (by decide)
  have h1 : 8192≤bounds "candidate_veq" := wide "candidate_veq" (by decide)
  simp [candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/64) (i.val/16) (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 8192≤8192).trans h1)
#axiomsClean candidate0_safe

theorem candidate1_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate1.surfaceBody initial := by
  have h0 : 8192≤bounds "candidate_veq" := wide "candidate_veq" (by decide)
  have h1 : 8192≤bounds "input1" := wide "input1" (by decide)
  have h2 : 8192≤bounds "candidate_vwhere" := wide "candidate_vwhere" (by decide)
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have sub := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 4 16 (i.val/16) i.val (by decide) (by decide)
    have whole := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 64 (i.val/64) (i.val/16%4*16+i.val%16) (by decide) (by decide)
    rw [Nat.mod_eq_of_lt sub] at whole
    simpa only [Nat.add_assoc] using whole.trans_le ((by decide : 8192≤8192).trans h0)
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 4 (i.val/64) (i.val/16) (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans h1)
  · intro i
    exact i.isLt.trans_le ((by decide : 8192≤8192).trans h2)
#axiomsClean candidate1_safe

theorem candidate2_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate2.surfaceBody initial := by
  have h0 : 8192≤bounds "candidate_vwhere" := wide "candidate_vwhere" (by decide)
  have h1 : 8192≤bounds "candidate_vsum_1" := wide "candidate_vsum_1" (by decide)
  simp [candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  simp [Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,integralMod,integralFloorDiv,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Region.cast]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have sub := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 4 16 k.val i.val (by decide) (by decide)
    rw [Nat.mod_eq_of_lt k.isLt] at sub
    have whole := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 64 (i.val/16) (k.val*16+i.val%16) (by decide) (by decide)
    rw [Nat.mod_eq_of_lt sub] at whole
    simpa only [Nat.add_assoc] using whole.trans_le ((by decide : 8192≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 2048≤8192).trans h1)
#axiomsClean candidate2_safe

theorem candidate3_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds candidate3.surfaceBody initial := by
  have h0 : 8192≤bounds "candidate_vsum_1" := wide "candidate_vsum_1" (by decide)
  have h1 : 8192≤bounds "out" := wide "out" (by decide)
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,sum_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt 128 16 (i.val/16) i.val (by decide) (by decide)).trans_le ((by decide : 2048≤8192).trans h0)
  · intro i
    exact i.isLt.trans_le ((by decide : 2048≤8192).trans h1)
#axiomsClean candidate3_safe

#axiomsClean witness_capacity
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem scatter_prefix_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds scatterPrefix initial := by
  simp [scatterPrefix,original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind]
  try simp [Safety.safeOp.eq_def]

theorem scatter_body_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (n : Nat) (initial : State Carrier) (h : Headers initial)
    (hn : initial.regs .nat [] "r4_lane"=some (fun _ => n)) :
    Safety.traceSafeList (model rest) bounds scatterBody initial := by
  have hv : 8192≤bounds "vwhere" := wide "vwhere" (by decide)
  have hx : 8192≤bounds "input1" := wide "input1" (by decide)
  simp [scatterBody,original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalComputeOp,evalOp_unfold,
    h.z,h.val,hn,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,
    integralMod,integralFloorDiv,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,bop]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt
      128 4 (i.val/17) n (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans hv)
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt
      128 4 (i.val/17) n (by decide) (by decide)).trans_le ((by decide : 512≤8192).trans hx)

theorem scatter_suffix_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) (h : Headers initial) :
    Safety.traceSafeList (model rest) bounds scatterSuffix initial := by
  have hw : 8192≤bounds "vscatter_1" := wide "vscatter_1" (by decide)
  simp [scatterSuffix,original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalComputeOp,evalOp_unfold,
    h.z,h.val,State.setReg,numeric,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,bop,store,
    State.scatter_regs]
  simp [Safety.safeOp.eq_def]
  intro i
  exact i.isLt.trans_le ((by decide : 2176≤8192).trans hw)

theorem original4_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) : Safety.traceSafeList (model rest) bounds original4.surfaceBody initial := by
  obtain ⟨t⟩ : Nonempty (ScatterTrace rest initial) := ⟨scatterTrace rest initial⟩
  have prefixRangeSafe : Safety.traceSafeList (model rest) bounds
      (scatterPrefix ++ [.forRangeDyn "r4_lane" (.constNat 0) (.constNat 4) (.constNat 1) scatterBody]) initial := by
    rw [Safety.traceSafeList_append]
    refine ⟨scatter_prefix_safe rest bounds initial,?_⟩
    intro after executed
    have same : after=t.p := Option.some.inj (executed.symm.trans t.hp)
    subst after
    have safeRange : Safety.rangeSafe (model rest) bounds "r4_lane" 0 4 1 scatterBody t.p := by
      apply Safety.rangeSafe_of_invariant (model rest) bounds "r4_lane" 4 1 scatterBody
        (fun _ s => Nonempty (Headers s))
      · intro q active s hs
        obtain ⟨h⟩ := hs
        exact scatter_body_safe rest bounds wide q _ (lane_headers s h q) (lane_reg s q)
      · intro q active s hs u ran
        obtain ⟨h⟩ := hs
        exact ⟨body_headers_run rest q _ u (lane_headers s h q) (lane_reg s q) ran⟩
      · exact ⟨prefix_headers_run rest initial t.p t.hp⟩
    simp [Safety.traceSafeList,Safety.stepSafe,Safety.safeOp,evalOp_unfold,step]
    refine ⟨safeRange,?_⟩
    split <;> trivial
  rw [scatter_code,←List.append_assoc,Safety.traceSafeList_append]
  refine ⟨prefixRangeSafe,?_⟩
  intro after executed
  have same : after=t.s3 := Option.some.inj (executed.symm.trans (scatter_range_run rest initial t))
  subst after
  exact scatter_suffix_safe rest bounds wide t.s3 (scatter_trace_headers rest initial t)

#axiomsClean scatter_prefix_safe
#axiomsClean scatter_body_safe
#axiomsClean scatter_suffix_safe
#axiomsClean original4_safe
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem original_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) (t : OriginalTrace rest initial) :
    Safety.traceSafeList (model rest) bounds originalSource.surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe rest bounds wide initial,?_⟩
  intro z0 hz0
  have same0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe rest bounds wide t.s0,?_⟩
  intro z1 hz1
  have same1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe rest bounds wide t.s1,?_⟩
  intro z2 hz2
  have same2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨original3_safe rest bounds wide t.s2,?_⟩
  intro z3 hz3
  have same3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨original4_safe rest bounds wide t.s3,?_⟩
  intro z4 hz4
  have same4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  exact original5_safe rest bounds wide t.s4
#axiomsClean original_trace_safe

theorem candidate_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State Carrier) (t : CandidateTrace rest initial) :
    Safety.traceSafeList (model rest) bounds candidateSource.surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe rest bounds wide initial,?_⟩
  intro z0 hz0
  have same0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe rest bounds wide t.s0,?_⟩
  intro z1 hz1
  have same1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe rest bounds wide t.s1,?_⟩
  intro z2 hz2
  have same2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  exact candidate3_safe rest bounds wide t.s2
#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource else originalSource

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io Carrier) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.bf16]

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := source candidate,backend := model rest,pids := fun _ => 0}] witnessState := by
  rw [scheduleSafe_singleton]
  cases candidate
  · exact original_trace_safe rest witnessBounds witness_capacity _ (originalTrace rest _)
  · exact candidate_trace_safe rest witnessBounds witness_capacity _ (candidateTrace rest _)

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
    runSchedule [{kernel := source Bool.false,backend := model rest,pids := fun _ => 0}] witnessState=some left ∧
    runSchedule [{kernel := source Bool.true,backend := model rest,pids := fun _ => 0}] witnessState=some right ∧
    left.mem "out" 0=Cell.mk .bf16 (value16 one16) ∧ right.mem "out" 0=Cell.mk .bf16 (value16 four16) := by
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial witnessState
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest seed) := ⟨originalTrace rest seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest seed) := ⟨candidateTrace rest seed⟩
  have data0 : ∀ k, Cell.read .int (seed.mem "input0" k)=0 := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  have data1 : ∀ k, Cell.read .bf16 (seed.mem "input1" k)=value16 one16 := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  refine ⟨left.s5,right.s3,?_,?_,original_output rest seed data0 data1 left,
    candidate_output rest seed data0 data1 right⟩
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using original_trace_run rest seed left
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using candidate_trace_run rest seed right

#axiomsClean witness_safe
#axiomsClean witness_outputs
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
open scoped VeriTile.Spec

/-- All four selected indices in each row are zero and all BF16 weights are
positive one. The original four-iteration scatter overwrites the same slot,
while the candidate sums all four selected weights. Complete safe execution
therefore writes BF16 one and four at output zero under the unchanged input
conditions and canonical typed IO. No numerical admission or native backend
conformance is asserted. -/
refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _ => True) domain ≡[R]
      pipeline rest Bool.true (fun _ => True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  have observation := VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.Observation.of_equiv (pipeline rest Bool.false (fun _ => True) domain)
    (pipeline rest Bool.true (fun _ => True) domain) R equivalent witnessVals
    ⟨witness_admissible,trivial⟩ witnessBounds witness_in_bounds witnessState witness_input_cells
  change VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.Observation.observe (pipeline rest Bool.false (fun _ => True) domain) witnessVals witnessState =
    VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.Observation.observe (pipeline rest Bool.true (fun _ => True) domain) witnessVals witnessState at observation
  simp only [VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.Observation.observe,pipeline,leftRun,rightRun,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (⟨0,by decide⟩ : Fin 1))
    ((⟨0,by decide⟩ : Fin 2048),PUnit.unit)
  simp only [io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.FP.io,VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.IO.core,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0)) = some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells

#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_indices_to_multihot_probs.SourceGraph
