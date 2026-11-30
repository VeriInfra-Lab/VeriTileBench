import bench.pretrain_kernels.tasks.local_deepgemm_grouped_wgrad.Proofs.FP.WordDot
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_deepgemm_grouped_wgrad.IO
import Mathlib.Tactic.FinCases
import VeriTile.Triton.Float.GuardedProgramIO
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton FP.Structural
abbrev Carrier := WordDot.Carrier
noncomputable abbrev model (rest : Algebra Carrier) : Algebra Carrier := WordDot.model rest
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph


namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def originalSource : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let out_ptr : RegionName := "out"
  let vmm_2_ptr : RegionName := "vmm_2"
  let vselect_backward_ptr : RegionName := "vselect_backward"
  let vmm_3_ptr : RegionName := "vmm_3"
  let vselect_backward_1_ptr : RegionName := "vselect_backward_1"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r0_row = tl.arange($(640))
    r0_col = tl.arange($(2048))
    r0_lane = tl.arange($(128))
    r0_left = tl.load($(input1_ptr) + ((((r0_lane[None, :] + $(128)) % $(256)) * $(640)) + (r0_row[:, None] % $(640))), dtype=tl.bfloat16)
    r0_right = tl.load($(input0_ptr) + ((((r0_lane[:, None] + $(128)) % $(256)) * $(2048)) + (r0_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r0_value = tl.dot(r0_left, r0_right)
    r0_value = r0_value.to(tl.bfloat16)
    tl.store($(vmm_2_ptr) + ((r0_row[:, None] * $(2048)) + r0_col[None, :]), r0_value)
    r1_z = tl.arange($(2621440))
    r1_value = tl.where((((r1_z / $(1310720)) % $(2)) == $(1)), tl.load($(vmm_2_ptr) + ((((r1_z / $(2048)) % $(640)) * $(2048)) + (r1_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(2621440)])
    tl.store($(vselect_backward_ptr) + r1_z, r1_value)
    r2_row = tl.arange($(640))
    r2_col = tl.arange($(2048))
    r2_lane = tl.arange($(128))
    r2_left = tl.load($(input1_ptr) + (((r2_lane[None, :] % $(256)) * $(640)) + (r2_row[:, None] % $(640))), dtype=tl.bfloat16)
    r2_right = tl.load($(input0_ptr) + (((r2_lane[:, None] % $(256)) * $(2048)) + (r2_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.bfloat16)
    tl.store($(vmm_3_ptr) + ((r2_row[:, None] * $(2048)) + r2_col[None, :]), r2_value)
    r3_z = tl.arange($(2621440))
    r3_value = tl.where((((r3_z / $(1310720)) % $(2)) == $(0)), tl.load($(vmm_3_ptr) + ((((r3_z / $(2048)) % $(640)) * $(2048)) + (r3_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(2621440)])
    tl.store($(vselect_backward_1_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(2621440))
    r4_value = (tl.load($(vselect_backward_ptr) + ((((r4_z / $(1310720)) % $(2)) * $(1310720)) + (((r4_z / $(2048)) % $(640)) * $(2048)) + (r4_z % $(2048))), dtype=tl.bfloat16) + tl.load($(vselect_backward_1_ptr) + ((((r4_z / $(1310720)) % $(2)) * $(1310720)) + (((r4_z / $(2048)) % $(640)) * $(2048)) + (r4_z % $(2048))), dtype=tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(2621440)])
    tl.store($(vadd_ptr) + r4_z, r4_value)
    z = tl.arange($(2621440))
    value = tl.load($(vadd_ptr) + ((((z / $(1310720)) % $(2)) * $(1310720)) + (((z / $(2048)) % $(640)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(2621440)])
    tl.store($(out_ptr) + z, value)
  }

def original0 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let vmm_2_ptr : RegionName := "vmm_2"
  triton {
    r0_row = tl.arange($(rows))
    r0_col = tl.arange($(cols))
    r0_lane = tl.arange($(128))
    r0_left = tl.load($(input1_ptr) + ((((r0_lane[None, :] + $(128)) % $(256)) * $(640)) + (r0_row[:, None] % $(640))), dtype=tl.bfloat16)
    r0_right = tl.load($(input0_ptr) + ((((r0_lane[:, None] + $(128)) % $(256)) * $(2048)) + (r0_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r0_value = tl.dot(r0_left, r0_right)
    r0_value = r0_value.to(tl.bfloat16)
    tl.store($(vmm_2_ptr) + ((r0_row[:, None] * $(cols)) + r0_col[None, :]), r0_value)
  }

def original0Execution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original0 rows cols).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original0Execution

def original1 (n : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vselect_backward_ptr : RegionName := "vselect_backward"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.where((((r1_z / $(1310720)) % $(2)) == $(1)), tl.load($(vmm_2_ptr) + ((((r1_z / $(2048)) % $(640)) * $(2048)) + (r1_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vselect_backward_ptr) + r1_z, r1_value)
  }

def original1Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original1 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original1Execution

def original2 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let vmm_3_ptr : RegionName := "vmm_3"
  triton {
    r2_row = tl.arange($(rows))
    r2_col = tl.arange($(cols))
    r2_lane = tl.arange($(128))
    r2_left = tl.load($(input1_ptr) + (((r2_lane[None, :] % $(256)) * $(640)) + (r2_row[:, None] % $(640))), dtype=tl.bfloat16)
    r2_right = tl.load($(input0_ptr) + (((r2_lane[:, None] % $(256)) * $(2048)) + (r2_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.bfloat16)
    tl.store($(vmm_3_ptr) + ((r2_row[:, None] * $(cols)) + r2_col[None, :]), r2_value)
  }

def original2Execution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original2 rows cols).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original2Execution

def original3 (n : Nat) : ComputeKernel :=
  let vmm_3_ptr : RegionName := "vmm_3"
  let vselect_backward_1_ptr : RegionName := "vselect_backward_1"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.where((((r3_z / $(1310720)) % $(2)) == $(0)), tl.load($(vmm_3_ptr) + ((((r3_z / $(2048)) % $(640)) * $(2048)) + (r3_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vselect_backward_1_ptr) + r3_z, r3_value)
  }

def original3Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original3 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original3Execution

def original4 (n : Nat) : ComputeKernel :=
  let vselect_backward_ptr : RegionName := "vselect_backward"
  let vselect_backward_1_ptr : RegionName := "vselect_backward_1"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r4_z = tl.arange($(n))
    r4_value = (tl.load($(vselect_backward_ptr) + ((((r4_z / $(1310720)) % $(2)) * $(1310720)) + (((r4_z / $(2048)) % $(640)) * $(2048)) + (r4_z % $(2048))), dtype=tl.bfloat16) + tl.load($(vselect_backward_1_ptr) + ((((r4_z / $(1310720)) % $(2)) * $(1310720)) + (((r4_z / $(2048)) % $(640)) * $(2048)) + (r4_z % $(2048))), dtype=tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vadd_ptr) + r4_z, r4_value)
  }

def original4Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original4 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original4Execution

def original5 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vadd_ptr : RegionName := "vadd"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vadd_ptr) + ((((z / $(1310720)) % $(2)) * $(1310720)) + (((z / $(2048)) % $(640)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def original5Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original5 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original5Execution

theorem original_stages : originalSource.surfaceBody =
    (original0 640 2048).surfaceBody ++ ((original1 2621440).surfaceBody ++ ((original2 640 2048).surfaceBody ++ ((original3 2621440).surfaceBody ++ ((original4 2621440).surfaceBody ++ ((original5 2621440).surfaceBody))))) := by rfl
#axiomsClean original_stages

def candidateSource : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let out_ptr : RegionName := "out"
  let vmm_2_ptr : RegionName := "vmm_2"
  let vmm_3_ptr : RegionName := "vmm_3"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  let candidate_vstack_ptr : RegionName := "candidate_vstack"
  triton {
    r0_row = tl.arange($(640))
    r0_col = tl.arange($(2048))
    r0_lane = tl.arange($(128))
    r0_left = tl.load($(input1_ptr) + ((((((r0_lane[None, :] * $(640)) + r0_row[:, None]) / $(640)) % $(256)) * $(640)) + (((r0_lane[None, :] * $(640)) + r0_row[:, None]) % $(640))), dtype=tl.bfloat16)
    r0_right = tl.load($(input0_ptr) + (((r0_lane[:, None] % $(256)) * $(2048)) + (r0_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r0_value = tl.dot(r0_left, r0_right)
    r0_value = r0_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_2_ptr) + ((r0_row[:, None] * $(2048)) + r0_col[None, :]), r0_value)
    r1_row = tl.arange($(640))
    r1_col = tl.arange($(2048))
    r1_lane = tl.arange($(128))
    r1_left = tl.load($(input1_ptr) + ((((((r1_lane[None, :] * $(640)) + r1_row[:, None] + $(81920)) / $(640)) % $(256)) * $(640)) + (((r1_lane[None, :] * $(640)) + r1_row[:, None] + $(81920)) % $(640))), dtype=tl.bfloat16)
    r1_right = tl.load($(input0_ptr) + ((((r1_lane[:, None] + $(128)) % $(256)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_3_ptr) + ((r1_row[:, None] * $(2048)) + r1_col[None, :]), r1_value)
    r2_z = tl.arange($(2621440))
    r2_value = tl.where(((r2_z / $(1310720)) % $(2)) < $(1), tl.load($(candidate_vmm_2_ptr) + ((((r2_z / $(2048)) % $(640)) * $(2048)) + (r2_z % $(2048))), dtype=tl.bfloat16), tl.load($(candidate_vmm_3_ptr) + ((((r2_z / $(2048)) % $(640)) * $(2048)) + (r2_z % $(2048))), dtype=tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(2621440)])
    tl.store($(candidate_vstack_ptr) + r2_z, r2_value)
    z = tl.arange($(2621440))
    value = tl.load($(candidate_vstack_ptr) + ((((z / $(1310720)) % $(2)) * $(1310720)) + (((z / $(2048)) % $(640)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(2621440)])
    tl.store($(out_ptr) + z, value)
  }

def candidate0 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  triton {
    r0_row = tl.arange($(rows))
    r0_col = tl.arange($(cols))
    r0_lane = tl.arange($(128))
    r0_left = tl.load($(input1_ptr) + ((((((r0_lane[None, :] * $(640)) + r0_row[:, None]) / $(640)) % $(256)) * $(640)) + (((r0_lane[None, :] * $(640)) + r0_row[:, None]) % $(640))), dtype=tl.bfloat16)
    r0_right = tl.load($(input0_ptr) + (((r0_lane[:, None] % $(256)) * $(2048)) + (r0_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r0_value = tl.dot(r0_left, r0_right)
    r0_value = r0_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_2_ptr) + ((r0_row[:, None] * $(cols)) + r0_col[None, :]), r0_value)
  }

def candidate0Execution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate0 rows cols).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate0Execution

def candidate1 (rows cols shift : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  triton {
    r1_row = tl.arange($(rows))
    r1_col = tl.arange($(cols))
    r1_lane = tl.arange($(128))
    r1_left = tl.load($(input1_ptr) + ((((((r1_lane[None, :] * $(640)) + r1_row[:, None] + $(shift)) / $(640)) % $(256)) * $(640)) + (((r1_lane[None, :] * $(640)) + r1_row[:, None] + $(shift)) % $(640))), dtype=tl.bfloat16)
    r1_right = tl.load($(input0_ptr) + ((((r1_lane[:, None] + $(128)) % $(256)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_3_ptr) + ((r1_row[:, None] * $(cols)) + r1_col[None, :]), r1_value)
  }

def candidate1Execution (rest : Algebra Carrier) (rows cols shift : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate1 rows cols shift).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate1Execution

def candidate2 (n : Nat) : ComputeKernel :=
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  let candidate_vstack_ptr : RegionName := "candidate_vstack"
  triton {
    r2_z = tl.arange($(n))
    r2_value = tl.where(((r2_z / $(1310720)) % $(2)) < $(1), tl.load($(candidate_vmm_2_ptr) + ((((r2_z / $(2048)) % $(640)) * $(2048)) + (r2_z % $(2048))), dtype=tl.bfloat16), tl.load($(candidate_vmm_3_ptr) + ((((r2_z / $(2048)) % $(640)) * $(2048)) + (r2_z % $(2048))), dtype=tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(candidate_vstack_ptr) + r2_z, r2_value)
  }

def candidate2Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate2 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate2Execution

def candidate3 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vstack_ptr : RegionName := "candidate_vstack"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vstack_ptr) + ((((z / $(1310720)) % $(2)) * $(1310720)) + (((z / $(2048)) % $(640)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate3Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate3 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate3Execution

theorem candidate_stages : candidateSource.surfaceBody =
    (candidate0 640 2048).surfaceBody ++ ((candidate1 640 2048 81920).surfaceBody ++ ((candidate2 2621440).surfaceBody ++ ((candidate3 2621440).surfaceBody))) := by rfl
#axiomsClean candidate_stages

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem narrow_zero : FP.cast .bf16 .ieeeValue (FP.Value.zero .fp32) = positiveZero := by decide +kernel


theorem original0_at_zero (rest : Algebra Carrier) (rows cols : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial : State Carrier)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl positiveTiny)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=.inl negativeTiny) :
    (original0Execution rest rows cols initial).val.mem "vmm_2" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  simp only [original0Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "vmm_2" _ _ 0 (Nat.mul_pos pr pc)]
  simp only [ofFloat,toFloat,data0,data1,id_eq]
  have valueFact := constant_wgrad_dot rest (m := rows) (n := cols)
    (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc))
  have cellFact := congrArg (fun x : Carrier => Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 x)) valueFact
  simpa only [cast_narrow,narrow_tiny] using cellFact

#axiomsClean original0_at_zero

theorem original1_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original1Execution rest n initial).val.mem "vselect_backward" 0 = Cell.mk .bf16 (.inl positiveZero) := by
  simp only [original1Execution]
  rw [dense_at n "vselect_backward" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean original1_at_zero

theorem original2_at_zero (rest : Algebra Carrier) (rows cols : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial : State Carrier)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl positiveTiny)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=.inl negativeTiny) :
    (original2Execution rest rows cols initial).val.mem "vmm_3" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  simp only [original2Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "vmm_3" _ _ 0 (Nat.mul_pos pr pc)]
  simp only [ofFloat,toFloat,data0,data1,id_eq]
  have valueFact := constant_wgrad_dot rest (m := rows) (n := cols)
    (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc))
  have cellFact := congrArg (fun x : Carrier => Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 x)) valueFact
  simpa only [cast_narrow,narrow_tiny] using cellFact

#axiomsClean original2_at_zero

theorem original3_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original3Execution rest n initial).val.mem "vselect_backward_1" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vmm_3" 0))) := by
  simp only [original3Execution]
  rw [dense_at n "vselect_backward_1" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean original3_at_zero

theorem original4_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original4Execution rest n initial).val.mem "vadd" 0 = Cell.mk .bf16 ((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "vselect_backward" 0)) (Cell.read .bf16 (initial.mem "vselect_backward_1" 0))) := by
  simp only [original4Execution]
  rw [dense_at n "vadd" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean original4_at_zero

theorem original5_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original5Execution rest n initial).val.mem "out" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vadd" 0))) := by
  simp only [original5Execution]
  rw [dense_at n "out" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean original5_at_zero

theorem candidate0_at_zero (rest : Algebra Carrier) (rows cols : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial : State Carrier)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl positiveTiny)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=.inl negativeTiny) :
    (candidate0Execution rest rows cols initial).val.mem "candidate_vmm_2" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  simp only [candidate0Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "candidate_vmm_2" _ _ 0 (Nat.mul_pos pr pc)]
  simp only [ofFloat,toFloat,data0,data1,id_eq]
  have valueFact := constant_wgrad_dot rest (m := rows) (n := cols)
    (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc))
  have cellFact := congrArg (fun x : Carrier => Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 x)) valueFact
  simpa only [cast_narrow,narrow_tiny] using cellFact

#axiomsClean candidate0_at_zero

theorem candidate1_at_zero (rest : Algebra Carrier) (rows cols : Nat) (shift : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial : State Carrier)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl positiveTiny)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=.inl negativeTiny) :
    (candidate1Execution rest rows cols shift initial).val.mem "candidate_vmm_3" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  simp only [candidate1Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "candidate_vmm_3" _ _ 0 (Nat.mul_pos pr pc)]
  simp only [ofFloat,toFloat,data0,data1,id_eq]
  have valueFact := constant_wgrad_dot rest (m := rows) (n := cols)
    (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc))
  have cellFact := congrArg (fun x : Carrier => Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 x)) valueFact
  simpa only [cast_narrow,narrow_tiny] using cellFact

#axiomsClean candidate1_at_zero

theorem candidate2_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate2Execution rest n initial).val.mem "candidate_vstack" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vmm_2" 0))) := by
  simp only [candidate2Execution]
  rw [dense_at n "candidate_vstack" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean candidate2_at_zero

theorem candidate3_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate3Execution rest n initial).val.mem "out" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vstack" 0))) := by
  simp only [candidate3Execution]
  rw [dense_at n "out" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean candidate3_at_zero

#axiomsClean narrow_zero
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

structure OriginalTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  s5 : State Carrier
  h0 : run (model rest) (original0 640 2048).surfaceBody initial = some s0
  h1 : run (model rest) (original1 2621440).surfaceBody s0 = some s1
  h2 : run (model rest) (original2 640 2048).surfaceBody s1 = some s2
  h3 : run (model rest) (original3 2621440).surfaceBody s2 = some s3
  h4 : run (model rest) (original4 2621440).surfaceBody s3 = some s4
  h5 : run (model rest) (original5 2621440).surfaceBody s4 = some s5

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest 640 2048 initial
  obtain ⟨s1,h1⟩ := original1Execution rest 2621440 s0
  obtain ⟨s2,h2⟩ := original2Execution rest 640 2048 s1
  obtain ⟨s3,h3⟩ := original3Execution rest 2621440 s2
  obtain ⟨s4,h4⟩ := original4Execution rest 2621440 s3
  obtain ⟨s5,h5⟩ := original5Execution rest 2621440 s4
  exact ⟨s0,s1,s2,s3,s4,s5,h0,h1,h2,h3,h4,h5⟩

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : OriginalTrace rest initial) :
    run (model rest) originalSource.surfaceBody initial = some t.s5 := by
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

theorem original0_frame_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original0 rows cols).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vmm_2" ∨ rows*cols≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(original0Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest rows cols initial).property)
  rw [same]
  simp only [original0Execution]
  exact FP.DenseTile.matrix_frame rows cols "vmm_2" _ _ q offset outside
#axiomsClean original0_frame_run

theorem original1_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vselect_backward" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(original1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest n initial).property)
  rw [same]
  simp only [original1Execution]
  exact dense_frame n "vselect_backward" _ _ q offset outside
#axiomsClean original1_frame_run

theorem original2_frame_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 rows cols).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vmm_3" ∨ rows*cols≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(original2Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest rows cols initial).property)
  rw [same]
  simp only [original2Execution]
  exact FP.DenseTile.matrix_frame rows cols "vmm_3" _ _ q offset outside
#axiomsClean original2_frame_run

theorem original3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vselect_backward_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  simp only [original3Execution]
  exact dense_frame n "vselect_backward_1" _ _ q offset outside
#axiomsClean original3_frame_run

theorem original4_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original4 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vadd" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(original4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest n initial).property)
  rw [same]
  simp only [original4Execution]
  exact dense_frame n "vadd" _ _ q offset outside
#axiomsClean original4_frame_run

theorem original5_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original5 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(original5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest n initial).property)
  rw [same]
  simp only [original5Execution]
  exact dense_frame n "out" _ _ q offset outside
#axiomsClean original5_frame_run

#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  h0 : run (model rest) (candidate0 640 2048).surfaceBody initial = some s0
  h1 : run (model rest) (candidate1 640 2048 81920).surfaceBody s0 = some s1
  h2 : run (model rest) (candidate2 2621440).surfaceBody s1 = some s2
  h3 : run (model rest) (candidate3 2621440).surfaceBody s2 = some s3

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution rest 640 2048 initial
  obtain ⟨s1,h1⟩ := candidate1Execution rest 640 2048 81920 s0
  obtain ⟨s2,h2⟩ := candidate2Execution rest 2621440 s1
  obtain ⟨s3,h3⟩ := candidate3Execution rest 2621440 s2
  exact ⟨s0,s1,s2,s3,h0,h1,h2,h3⟩

theorem candidate_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : CandidateTrace rest initial) :
    run (model rest) candidateSource.surfaceBody initial = some t.s3 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  exact t.h3

theorem candidate0_frame_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 rows cols).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vmm_2" ∨ rows*cols≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate0Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest rows cols initial).property)
  rw [same]
  simp only [candidate0Execution]
  exact FP.DenseTile.matrix_frame rows cols "candidate_vmm_2" _ _ q offset outside
#axiomsClean candidate0_frame_run

theorem candidate1_frame_run (rest : Algebra Carrier) (rows cols : Nat) (shift : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 rows cols shift).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vmm_3" ∨ rows*cols≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate1Execution rest rows cols shift initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest rows cols shift initial).property)
  rw [same]
  simp only [candidate1Execution]
  exact FP.DenseTile.matrix_frame rows cols "candidate_vmm_3" _ _ q offset outside
#axiomsClean candidate1_frame_run

theorem candidate2_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vstack" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest n initial).property)
  rw [same]
  simp only [candidate2Execution]
  exact dense_frame n "candidate_vstack" _ _ q offset outside
#axiomsClean candidate2_frame_run

theorem candidate3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  simp only [candidate3Execution]
  exact dense_frame n "out" _ _ q offset outside
#axiomsClean candidate3_frame_run

#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original0_at_run (rest : Algebra Carrier) (rows cols : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial final : State Carrier) (executed : run (model rest) (original0 rows cols).surfaceBody initial = some final)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl positiveTiny)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=.inl negativeTiny) :
    final.mem "vmm_2" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  have same : final=(original0Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest rows cols initial).property)
  rw [same]
  exact original0_at_zero rest rows cols pr pc initial data0 data1

theorem original1_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (original1 n).surfaceBody initial = some final) :
    final.mem "vselect_backward" 0 = Cell.mk .bf16 (.inl positiveZero) := by
  have same : final=(original1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest n initial).property)
  rw [same]
  exact original1_at_zero rest n positive initial

theorem original2_at_run (rest : Algebra Carrier) (rows cols : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial final : State Carrier) (executed : run (model rest) (original2 rows cols).surfaceBody initial = some final)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl positiveTiny)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=.inl negativeTiny) :
    final.mem "vmm_3" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  have same : final=(original2Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest rows cols initial).property)
  rw [same]
  exact original2_at_zero rest rows cols pr pc initial data0 data1

theorem original3_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (original3 n).surfaceBody initial = some final) :
    final.mem "vselect_backward_1" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vmm_3" 0))) := by
  have same : final=(original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  exact original3_at_zero rest n positive initial

theorem original4_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (original4 n).surfaceBody initial = some final) :
    final.mem "vadd" 0 = Cell.mk .bf16 ((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "vselect_backward" 0)) (Cell.read .bf16 (initial.mem "vselect_backward_1" 0))) := by
  have same : final=(original4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest n initial).property)
  rw [same]
  exact original4_at_zero rest n positive initial

theorem original5_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (original5 n).surfaceBody initial = some final) :
    final.mem "out" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vadd" 0))) := by
  have same : final=(original5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest n initial).property)
  rw [same]
  exact original5_at_zero rest n positive initial

theorem candidate0_at_run (rest : Algebra Carrier) (rows cols : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial final : State Carrier) (executed : run (model rest) (candidate0 rows cols).surfaceBody initial = some final)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl positiveTiny)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=.inl negativeTiny) :
    final.mem "candidate_vmm_2" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  have same : final=(candidate0Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest rows cols initial).property)
  rw [same]
  exact candidate0_at_zero rest rows cols pr pc initial data0 data1

theorem candidate1_at_run (rest : Algebra Carrier) (rows cols : Nat) (shift : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial final : State Carrier) (executed : run (model rest) (candidate1 rows cols shift).surfaceBody initial = some final)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl positiveTiny)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=.inl negativeTiny) :
    final.mem "candidate_vmm_3" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  have same : final=(candidate1Execution rest rows cols shift initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest rows cols shift initial).property)
  rw [same]
  exact candidate1_at_zero rest rows cols shift pr pc initial data0 data1

theorem candidate2_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (candidate2 n).surfaceBody initial = some final) :
    final.mem "candidate_vstack" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vmm_2" 0))) := by
  have same : final=(candidate2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest n initial).property)
  rw [same]
  exact candidate2_at_zero rest n positive initial

theorem candidate3_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (candidate3 n).surfaceBody initial = some final) :
    final.mem "out" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vstack" 0))) := by
  have same : final=(candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  exact candidate3_at_zero rest n positive initial

theorem original_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl positiveTiny)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=.inl negativeTiny)
    (t : OriginalTrace rest initial) : t.s5.mem "out" 0 = Cell.mk .bf16 (.inl positiveZero) := by
  have d0 : ∀ k, Cell.read .bf16 (t.s1.mem "input0" k)=.inl positiveTiny := by
    intro k
    rw [original1_frame_run rest 2621440 t.s0 t.s1 t.h1 "input0" k (Or.inl (by decide)),
      original0_frame_run rest 640 2048 initial t.s0 t.h0 "input0" k (Or.inl (by decide))]
    exact data0 k
  have d1 : ∀ k, Cell.read .bf16 (t.s1.mem "input1" k)=.inl negativeTiny := by
    intro k
    rw [original1_frame_run rest 2621440 t.s0 t.s1 t.h1 "input1" k (Or.inl (by decide)),
      original0_frame_run rest 640 2048 initial t.s0 t.h0 "input1" k (Or.inl (by decide))]
    exact data1 k
  have v1 : t.s1.mem "vselect_backward" 0 = Cell.mk .bf16 (.inl positiveZero) :=
    original1_at_run rest 2621440 (by decide) t.s0 t.s1 t.h1
  have v2 : t.s2.mem "vmm_3" 0 = Cell.mk .bf16 (.inl negativeZero) :=
    original2_at_run rest 640 2048 (by decide) (by decide) t.s1 t.s2 t.h2 d0 d1
  have v3 : t.s3.mem "vselect_backward_1" 0 = Cell.mk .bf16 (.inl negativeZero) := by
    rw [original3_at_run rest 2621440 (by decide) t.s2 t.s3 t.h3,v2]
    simp only [Cell.read_same]
  have v4 : t.s4.mem "vadd" 0 = Cell.mk .bf16 (.inl positiveZero) := by
    rw [original4_at_run rest 2621440 (by decide) t.s3 t.s4 t.h4]
    rw [original3_frame_run rest 2621440 t.s2 t.s3 t.h3 "vselect_backward" 0 (Or.inl (by decide)),
      original2_frame_run rest 640 2048 t.s1 t.s2 t.h2 "vselect_backward" 0 (Or.inl (by decide))]
    simp only [v1,v3,Cell.read_same,model_add16,pad_left]
  rw [original5_at_run rest 2621440 (by decide) t.s4 t.s5 t.h5,v4]
  simp only [Cell.read_same]

theorem candidate_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl positiveTiny)
    (data1 : ∀ k, Cell.read .bf16 (initial.mem "input1" k)=.inl negativeTiny)
    (t : CandidateTrace rest initial) : t.s3.mem "out" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  have v0 : t.s0.mem "candidate_vmm_2" 0 = Cell.mk .bf16 (.inl negativeZero) :=
    candidate0_at_run rest 640 2048 (by decide) (by decide) initial t.s0 t.h0 data0 data1
  have v2 : t.s2.mem "candidate_vstack" 0 = Cell.mk .bf16 (.inl negativeZero) := by
    rw [candidate2_at_run rest 2621440 (by decide) t.s1 t.s2 t.h2]
    rw [candidate1_frame_run rest 640 2048 81920 t.s0 t.s1 t.h1 "candidate_vmm_2" 0 (Or.inl (by decide)),v0]
    simp only [Cell.read_same]
  rw [candidate3_at_run rest 2621440 (by decide) t.s2 t.s3 t.h3,v2]
  simp only [Cell.read_same]

#axiomsClean original0_at_run

#axiomsClean original1_at_run

#axiomsClean original2_at_run

#axiomsClean original3_at_run

#axiomsClean original4_at_run

#axiomsClean original5_at_run

#axiomsClean original_trace_output

#axiomsClean candidate0_at_run

#axiomsClean candidate1_at_run

#axiomsClean candidate2_at_run

#axiomsClean candidate3_at_run

#axiomsClean candidate_trace_output

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original0_safe (rest : Algebra Carrier) (rows cols : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input1") (hr1 : 524288≤bounds "input0")
    (hw : rows*cols≤bounds "vmm_2") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original0 rows cols).surfaceBody initial := by
  simp [original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : ((((k.val + 128) % 256) * 640) + (i.val % 640)) < bounds "input1" := by
      omega
    simpa using addressBound
  · intro i k
    have addressBound : ((((i.val + 128) % 256) * 2048) + (k.val % 2048)) < bounds "input0" := by
      omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem original1_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 1310720≤bounds "vmm_2")
    (hw : n≤bounds "vselect_backward") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original1 n).surfaceBody initial := by
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "vmm_2" := by
      omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original2_safe (rest : Algebra Carrier) (rows cols : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input1") (hr1 : 524288≤bounds "input0")
    (hw : rows*cols≤bounds "vmm_3") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original2 rows cols).surfaceBody initial := by
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : (((k.val % 256) * 640) + (i.val % 640)) < bounds "input1" := by
      omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 256) * 2048) + (k.val % 2048)) < bounds "input0" := by
      omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem original3_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 1310720≤bounds "vmm_3")
    (hw : n≤bounds "vselect_backward_1") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original3 n).surfaceBody initial := by
  simp [original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "vmm_3" := by
      omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original4_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 2621440≤bounds "vselect_backward") (hr1 : 2621440≤bounds "vselect_backward_1")
    (hw : n≤bounds "vadd") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original4 n).surfaceBody initial := by
  simp [original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "vselect_backward" := by
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "vselect_backward_1" := by
      omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original5_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 2621440≤bounds "vadd")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original5 n).surfaceBody initial := by
  simp [original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "vadd" := by
      omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem candidate0_safe (rest : Algebra Carrier) (rows cols : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input1") (hr1 : 524288≤bounds "input0")
    (hw : rows*cols≤bounds "candidate_vmm_2") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate0 rows cols).surfaceBody initial := by
  simp [candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : ((((((k.val * 640) + i.val) / 640) % 256) * 640) + (((k.val * 640) + i.val) % 640)) < bounds "input1" := by
      omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 256) * 2048) + (k.val % 2048)) < bounds "input0" := by
      omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem candidate1_safe (rest : Algebra Carrier) (rows cols : Nat) (shift : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input1") (hr1 : 524288≤bounds "input0")
    (hw : rows*cols≤bounds "candidate_vmm_3") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate1 rows cols shift).surfaceBody initial := by
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : ((((((k.val * 640) + i.val + shift) / 640) % 256) * 640) + (((k.val * 640) + i.val + shift) % 640)) < bounds "input1" := by
      omega
    simpa using addressBound
  · intro i k
    have addressBound : ((((i.val + 128) % 256) * 2048) + (k.val % 2048)) < bounds "input0" := by
      omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem candidate2_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 1310720≤bounds "candidate_vmm_2") (hr1 : 1310720≤bounds "candidate_vmm_3")
    (hw : n≤bounds "candidate_vstack") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate2 n).surfaceBody initial := by
  simp [candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "candidate_vmm_2" := by
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "candidate_vmm_3" := by
      omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem candidate3_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 2621440≤bounds "candidate_vstack")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate3 n).surfaceBody initial := by
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "candidate_vstack" := by
      omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (h0 : 524288≤bounds "input0")
    (h1 : 163840≤bounds "input1")
    (h2 : 1310720≤bounds "vmm_2")
    (h3 : 2621440≤bounds "vselect_backward")
    (h4 : 1310720≤bounds "vmm_3")
    (h5 : 2621440≤bounds "vselect_backward_1")
    (h6 : 2621440≤bounds "vadd")
    (h7 : 2621440≤bounds "out")
    (initial : State Carrier) (t : OriginalTrace rest initial) :
    Safety.traceSafeList (model rest) bounds originalSource.surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe rest 640 2048 bounds h1 h0 h2 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe rest 2621440 bounds h2 h3 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe rest 640 2048 bounds h1 h0 h4 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨original3_safe rest 2621440 bounds h4 h5 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨original4_safe rest 2621440 bounds h3 h5 h6 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  exact original5_safe rest 2621440 bounds h6 h7 t.s4

theorem candidate_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (h0 : 524288≤bounds "input0")
    (h1 : 163840≤bounds "input1")
    (h2 : 1310720≤bounds "candidate_vmm_2")
    (h3 : 1310720≤bounds "candidate_vmm_3")
    (h4 : 2621440≤bounds "candidate_vstack")
    (h5 : 2621440≤bounds "out")
    (initial : State Carrier) (t : CandidateTrace rest initial) :
    Safety.traceSafeList (model rest) bounds candidateSource.surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe rest 640 2048 bounds h1 h0 h2 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe rest 640 2048 81920 bounds h1 h0 h3 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe rest 2621440 bounds h2 h3 h4 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  exact candidate3_safe rest 2621440 bounds h4 h5 t.s2

#axiomsClean original0_safe

#axiomsClean original1_safe

#axiomsClean original2_safe

#axiomsClean original3_safe

#axiomsClean original4_safe

#axiomsClean original5_safe

#axiomsClean original_trace_safe

#axiomsClean candidate0_safe

#axiomsClean candidate1_safe

#axiomsClean candidate2_safe

#axiomsClean candidate3_safe

#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource else originalSource
abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.admissible α

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io Carrier) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.bf16]

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun _ => .inl positiveTiny
  · exact fun _ => .inl negativeTiny

def witnessState : State Carrier where
  mem := fun region _ => Cell.mk .bf16 (if region="input0" then .inl positiveTiny else .inl negativeTiny)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def witnessBounds (region : RegionName) : Nat :=
  if region ∈ (io Carrier).buffers then
    if region="input0" then 524288 else
    if region="input1" then 163840 else
    if region ∈ (["vmm_2","vmm_3","candidate_vmm_2","candidate_vmm_3"] : List RegionName) then 1310720 else 2621440
  else 0

theorem witness_admissible : admissible witnessVals := by trivial

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro region outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [524288] at j
      change TileShape.linearIndex [524288] j < witnessBounds "input0"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt
    · change TileIndex [163840] at j
      change TileShape.linearIndex [163840] j < witnessBounds "input1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt
  · intro o j active
    fin_cases o
    change TileIndex [2621440] at j
    change TileShape.linearIndex [2621440] j < witnessBounds "out"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt
  · intro k j active
    fin_cases k
    · change TileIndex [1310720] at j
      change TileShape.linearIndex [1310720] j < witnessBounds "vmm_2"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt
    · change TileIndex [2621440] at j
      change TileShape.linearIndex [2621440] j < witnessBounds "vselect_backward"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt
    · change TileIndex [1310720] at j
      change TileShape.linearIndex [1310720] j < witnessBounds "vmm_3"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt
    · change TileIndex [2621440] at j
      change TileShape.linearIndex [2621440] j < witnessBounds "vselect_backward_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt
    · change TileIndex [2621440] at j
      change TileShape.linearIndex [2621440] j < witnessBounds "vadd"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt
    · change TileIndex [1310720] at j
      change TileShape.linearIndex [1310720] j < witnessBounds "candidate_vmm_2"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt
    · change TileIndex [1310720] at j
      change TileShape.linearIndex [1310720] j < witnessBounds "candidate_vmm_3"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt
    · change TileIndex [2621440] at j
      change TileShape.linearIndex [2621440] j < witnessBounds "candidate_vstack"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core] using j.1.isLt

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i <;> rfl

theorem output_distinct : Cell.mk .bf16 (.inl positiveZero : Carrier) ≠ Cell.mk .bf16 (.inl negativeZero : Carrier) := by
  intro same
  have words := congrArg (fun c => Cell.read .bf16 c) same
  simp only [Cell.read_same] at words
  exact distinct (Sum.inl.inj words)

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := source candidate,backend := model rest,pids := fun _ => 0}] witnessState := by
  rw [scheduleSafe_singleton]
  cases candidate
  · exact original_trace_safe rest witnessBounds (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) _ (originalTrace rest _)
  · exact candidate_trace_safe rest witnessBounds (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core]) _ (candidateTrace rest _)

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
    runSchedule [{kernel := source Bool.false,backend := model rest,pids := fun _ => 0}] witnessState = some left ∧
    runSchedule [{kernel := source Bool.true,backend := model rest,pids := fun _ => 0}] witnessState = some right ∧
    left.mem "out" 0 = Cell.mk .bf16 (.inl positiveZero) ∧ right.mem "out" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial witnessState
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest seed) := ⟨originalTrace rest seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest seed) := ⟨candidateTrace rest seed⟩
  have data0 : ∀ k, Cell.read .bf16 (seed.mem "input0" k)=.inl positiveTiny := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  have data1 : ∀ k, Cell.read .bf16 (seed.mem "input1" k)=.inl negativeTiny := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  refine ⟨left.s5,right.s3,?_,?_,original_trace_output rest seed data0 data1 left,
    candidate_trace_output rest seed data0 data1 right⟩
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using original_trace_run rest seed left
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using candidate_trace_run rest seed right

#axiomsClean witness_admissible
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean output_distinct
#axiomsClean witness_safe
#axiomsClean witness_outputs
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.Observation
open VeriTile Triton FP.Structural
noncomputable section

abbrev Cells {α : Type} (io : ProgramIO α α) :=
  (o : Fin io.outputs.length) → TileIndex io.outputs[o].shape → Option (Cell α)

def observe {α : Type} [Inhabited α] {io : ProgramIO α α}
    {allowed : io.Inputs → Prop} {domain : FP.Guarded.Domain α}
    (p : ProgramIO.GuardedProgram io allowed domain) (vals : io.Inputs) (initial : State α) :
    Option (Cells io) := by
  classical
  exact (runSchedule p.jobs initial).map fun final o j =>
    if io.outputMask o vals j then some (mapCell id (final.mem io.outputs[o].buf (io.write o vals j))) else none

theorem of_equivalent {α : Type} [Inhabited α] {io : ProgramIO α α}
    {allowed : io.Inputs → Prop} {domain : FP.Guarded.Domain α}
    (p q : ProgramIO.GuardedProgram io allowed domain)
    (equivalent : ProgramIO.GuardedProgram.Equivalent p q)
    (vals : io.Inputs) (permitted : allowed vals) (bounds : RegionName → Nat)
    (bounded : io.InBounds bounds vals) (initial : State α) (inputs : io.InputCells vals initial) :
    observe p vals initial = observe q vals initial := by
  obtain ⟨_,_,left,right,hl,hr,outputs,_,_⟩ := equivalent vals permitted bounds bounded initial inputs
  have hleft : runSchedule p.jobs initial = some left := by
    simpa [ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO] using hl
  have hright : runSchedule q.jobs initial = some right := by
    simpa [ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO] using hr
  simp only [observe,hleft,hright,Option.map_some]
  congr 1
  funext o j
  by_cases active : io.outputMask o vals j
  · simp only [if_pos active]
    exact congrArg some (outputs o j active)
  · simp only [if_neg active]

open scoped VeriTile.Spec
/-- Every complete guarded program derivation preserves its actual observed
partial execution. A syntax edge has equal complete implementation context;
structural/numerical edges carry the full independently checked IO judgment. -/
theorem of_equiv {α : Type} [Inhabited α] {io : ProgramIO α α}
    {allowed : io.Inputs → Prop} {domain : FP.Guarded.Domain α}
    (p q : ProgramIO.GuardedProgram io allowed domain) (R : Spec.Assumptions FP.GuardedFragment)
    (equivalent : p ≡[R] q) (vals : io.Inputs) (permitted : allowed vals)
    (bounds : RegionName → Nat) (bounded : io.InBounds bounds vals)
    (initial : State α) (inputs : io.InputCells vals initial) :
    observe p vals initial = observe q vals initial := by
  have derivation := equivalent.derivation
  change Spec.ProgramDerivation (fun p q => ProgramIO.GuardedProgram.Equivalent p q) R p q at derivation
  clear equivalent
  induction derivation with
  | refl p => rfl
  | «syntax» signature context proof =>
    change _ = _ at context
    subst_vars
    rfl
  | structural signature proof => exact of_equivalent _ _ proof vals permitted bounds bounded initial inputs
  | numerical signature proof => exact of_equivalent _ _ proof.2.2 vals permitted bounds bounded initial inputs
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second

#axiomsClean of_equivalent
#axiomsClean of_equiv
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.Observation

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
open scoped VeriTile.Spec

/-- All BF16 input1 cells equal -2^-74 and input0 cells equal 2^-74.
The ordered FP32 dots sum finite subnormals and narrow to BF16 negative zero.
Both actual complete source programs execute safely. Padding followed by BF16
addition writes positive zero at output offset zero, while concatenation keeps
negative zero. This strict word-level software-model witness is independent
of numerical rewrite admission and does not assert native backend conformance. -/
refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _ => True) domain ≡[R]
      pipeline rest Bool.true (fun _ => True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  have observation := Observation.of_equiv (pipeline rest Bool.false (fun _ => True) domain)
    (pipeline rest Bool.true (fun _ => True) domain) R equivalent witnessVals
    ⟨witness_admissible,trivial⟩ witnessBounds witness_in_bounds witnessState witness_input_cells
  change Observation.observe (pipeline rest Bool.false (fun _ => True) domain) witnessVals witnessState =
    Observation.observe (pipeline rest Bool.true (fun _ => True) domain) witnessVals witnessState at observation
  simp only [Observation.observe,pipeline,leftRun,rightRun,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (⟨0,by decide⟩ : Fin 1))
    ((⟨0,by decide⟩ : Fin 2621440),PUnit.unit)
  simp only [io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.IO.core,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0)) = some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells

#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph