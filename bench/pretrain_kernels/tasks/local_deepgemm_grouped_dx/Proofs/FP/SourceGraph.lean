import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_deepgemm_grouped_wgrad.Proofs.FP.WordDot
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_deepgemm_grouped_dx.IO
import Mathlib.Tactic.FinCases
import VeriTile.Triton.Float.GuardedProgramIO
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton FP.Structural
abbrev Carrier := VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot.Carrier
noncomputable abbrev model (rest : Algebra Carrier) : Algebra Carrier := VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot.model rest
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph


namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def originalSource : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let vmm_2_ptr : RegionName := "vmm_2"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vmm_3_ptr : RegionName := "vmm_3"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r0_z = tl.arange($(2621440))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(1310720)) % $(2)) * $(1310720)) + (((r0_z / $(2048)) % $(640)) * $(2048)) + (r0_z % $(2048))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(2621440)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
    r1_row = tl.arange($(128))
    r1_col = tl.arange($(2048))
    r1_lane = tl.arange($(640))
    r1_left = tl.load($(input0_ptr) + ((((r1_row[:, None] + $(128)) % $(256)) * $(640)) + (r1_lane[None, :] % $(640))), dtype=tl.bfloat16)
    r1_right = tl.load($(vmul_ptr) + (((r1_lane[:, None] % $(640)) * $(2048)) + (r1_col[None, :] % $(2048)) + $(1310720)), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.bfloat16)
    tl.store($(vmm_2_ptr) + ((r1_row[:, None] * $(2048)) + r1_col[None, :]), r1_value)
    r2_z = tl.arange($(524288))
    r2_value = tl.where(((((r2_z / $(2048)) % $(256)) >= $(128)) & (((r2_z / $(2048)) % $(256)) < $(256)) & ((((r2_z / $(2048)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(vmm_2_ptr) + ((((((r2_z / $(2048)) % $(256)) - $(128)) % $(128)) * $(2048)) + (r2_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(524288)])
    tl.store($(vslice_backward_ptr) + r2_z, r2_value)
    r3_row = tl.arange($(128))
    r3_col = tl.arange($(2048))
    r3_lane = tl.arange($(640))
    r3_left = tl.load($(input0_ptr) + (((r3_row[:, None] % $(256)) * $(640)) + (r3_lane[None, :] % $(640))), dtype=tl.bfloat16)
    r3_right = tl.load($(vmul_ptr) + (((r3_lane[:, None] % $(640)) * $(2048)) + (r3_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r3_value = tl.dot(r3_left, r3_right)
    r3_value = r3_value.to(tl.bfloat16)
    tl.store($(vmm_3_ptr) + ((r3_row[:, None] * $(2048)) + r3_col[None, :]), r3_value)
    r4_z = tl.arange($(524288))
    r4_value = tl.where(((((r4_z / $(2048)) % $(256)) >= $(0)) & (((r4_z / $(2048)) % $(256)) < $(128)) & ((((r4_z / $(2048)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(vmm_3_ptr) + ((((((r4_z / $(2048)) % $(256)) - $(0)) % $(128)) * $(2048)) + (r4_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(524288)])
    tl.store($(vslice_backward_1_ptr) + r4_z, r4_value)
    r5_z = tl.arange($(524288))
    r5_value = (tl.load($(vslice_backward_ptr) + ((((r5_z / $(2048)) % $(256)) * $(2048)) + (r5_z % $(2048))), dtype=tl.bfloat16) + tl.load($(vslice_backward_1_ptr) + ((((r5_z / $(2048)) % $(256)) * $(2048)) + (r5_z % $(2048))), dtype=tl.bfloat16))
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(524288)])
    tl.store($(vadd_ptr) + r5_z, r5_value)
    z = tl.arange($(524288))
    value = tl.load($(vadd_ptr) + ((((z / $(2048)) % $(256)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(524288)])
    tl.store($(out_ptr) + z, value)
  }

def original0 (n : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r0_z = tl.arange($(n))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(1310720)) % $(2)) * $(1310720)) + (((r0_z / $(2048)) % $(640)) * $(2048)) + (r0_z % $(2048))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
  }

def original0Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original0 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original0Execution

def original1 (rows cols offset : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vmul_ptr : RegionName := "vmul"
  let vmm_2_ptr : RegionName := "vmm_2"
  triton {
    r1_row = tl.arange($(rows))
    r1_col = tl.arange($(cols))
    r1_lane = tl.arange($(640))
    r1_left = tl.load($(input0_ptr) + ((((r1_row[:, None] + $(128)) % $(256)) * $(640)) + (r1_lane[None, :] % $(640))), dtype=tl.bfloat16)
    r1_right = tl.load($(vmul_ptr) + (((r1_lane[:, None] % $(640)) * $(2048)) + (r1_col[None, :] % $(2048)) + $(offset)), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.bfloat16)
    tl.store($(vmm_2_ptr) + ((r1_row[:, None] * $(cols)) + r1_col[None, :]), r1_value)
  }

def original1Execution (rest : Algebra Carrier) (rows cols offset : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original1 rows cols offset).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original1Execution

def original2 (n : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  triton {
    r2_z = tl.arange($(n))
    r2_value = tl.where(((((r2_z / $(2048)) % $(256)) >= $(128)) & (((r2_z / $(2048)) % $(256)) < $(256)) & ((((r2_z / $(2048)) % $(256)) - $(128)) % $(1) == $(0))), tl.load($(vmm_2_ptr) + ((((((r2_z / $(2048)) % $(256)) - $(128)) % $(128)) * $(2048)) + (r2_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(vslice_backward_ptr) + r2_z, r2_value)
  }

def original2Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original2 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original2Execution

def original3 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vmul_ptr : RegionName := "vmul"
  let vmm_3_ptr : RegionName := "vmm_3"
  triton {
    r3_row = tl.arange($(rows))
    r3_col = tl.arange($(cols))
    r3_lane = tl.arange($(640))
    r3_left = tl.load($(input0_ptr) + (((r3_row[:, None] % $(256)) * $(640)) + (r3_lane[None, :] % $(640))), dtype=tl.bfloat16)
    r3_right = tl.load($(vmul_ptr) + (((r3_lane[:, None] % $(640)) * $(2048)) + (r3_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r3_value = tl.dot(r3_left, r3_right)
    r3_value = r3_value.to(tl.bfloat16)
    tl.store($(vmm_3_ptr) + ((r3_row[:, None] * $(cols)) + r3_col[None, :]), r3_value)
  }

def original3Execution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original3 rows cols).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original3Execution

def original4 (n : Nat) : ComputeKernel :=
  let vmm_3_ptr : RegionName := "vmm_3"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r4_z = tl.arange($(n))
    r4_value = tl.where(((((r4_z / $(2048)) % $(256)) >= $(0)) & (((r4_z / $(2048)) % $(256)) < $(128)) & ((((r4_z / $(2048)) % $(256)) - $(0)) % $(1) == $(0))), tl.load($(vmm_3_ptr) + ((((((r4_z / $(2048)) % $(256)) - $(0)) % $(128)) * $(2048)) + (r4_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vslice_backward_1_ptr) + r4_z, r4_value)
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
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r5_z = tl.arange($(n))
    r5_value = (tl.load($(vslice_backward_ptr) + ((((r5_z / $(2048)) % $(256)) * $(2048)) + (r5_z % $(2048))), dtype=tl.bfloat16) + tl.load($(vslice_backward_1_ptr) + ((((r5_z / $(2048)) % $(256)) * $(2048)) + (r5_z % $(2048))), dtype=tl.bfloat16))
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vadd_ptr) + r5_z, r5_value)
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

def original6 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vadd_ptr : RegionName := "vadd"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vadd_ptr) + ((((z / $(2048)) % $(256)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def original6Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original6 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original6Execution

theorem original_stages : originalSource.surfaceBody =
    (original0 2621440).surfaceBody ++ ((original1 128 2048 1310720).surfaceBody ++ ((original2 524288).surfaceBody ++ ((original3 128 2048).surfaceBody ++ ((original4 524288).surfaceBody ++ ((original5 524288).surfaceBody ++ ((original6 524288).surfaceBody)))))) := by rfl
#axiomsClean original_stages

def candidateSource : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let vmm_2_ptr : RegionName := "vmm_2"
  let vmm_3_ptr : RegionName := "vmm_3"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  triton {
    r0_z = tl.arange($(2621440))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(1310720)) % $(2)) * $(1310720)) + (((r0_z / $(2048)) % $(640)) * $(2048)) + (r0_z % $(2048))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(2621440)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
    r1_row = tl.arange($(128))
    r1_col = tl.arange($(2048))
    r1_lane = tl.arange($(640))
    r1_left = tl.load($(input0_ptr) + ((((((r1_row[:, None] * $(640)) + r1_lane[None, :]) / $(640)) % $(256)) * $(640)) + (((r1_row[:, None] * $(640)) + r1_lane[None, :]) % $(640))), dtype=tl.bfloat16)
    r1_right = tl.load($(candidate_vmul_ptr) + (((r1_lane[:, None] % $(640)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_2_ptr) + ((r1_row[:, None] * $(2048)) + r1_col[None, :]), r1_value)
    r2_row = tl.arange($(128))
    r2_col = tl.arange($(2048))
    r2_lane = tl.arange($(640))
    r2_left = tl.load($(input0_ptr) + ((((((r2_row[:, None] * $(640)) + r2_lane[None, :] + $(81920)) / $(640)) % $(256)) * $(640)) + (((r2_row[:, None] * $(640)) + r2_lane[None, :] + $(81920)) % $(640))), dtype=tl.bfloat16)
    r2_right = tl.load($(candidate_vmul_ptr) + (((r2_lane[:, None] % $(640)) * $(2048)) + (r2_col[None, :] % $(2048)) + $(1310720)), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_3_ptr) + ((r2_row[:, None] * $(2048)) + r2_col[None, :]), r2_value)
    r3_z = tl.arange($(524288))
    r3_value = tl.where(((r3_z / $(2048)) % $(256)) < $(128), tl.load($(candidate_vmm_2_ptr) + ((((((r3_z / $(2048)) % $(256)) - $(0)) % $(128)) * $(2048)) + (r3_z % $(2048))), dtype=tl.bfloat16), tl.load($(candidate_vmm_3_ptr) + ((((((r3_z / $(2048)) % $(256)) - $(128)) % $(128)) * $(2048)) + (r3_z % $(2048))), dtype=tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(524288)])
    tl.store($(candidate_vcat_1_ptr) + r3_z, r3_value)
    z = tl.arange($(524288))
    value = tl.load($(candidate_vcat_1_ptr) + ((((z / $(2048)) % $(256)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(524288)])
    tl.store($(out_ptr) + z, value)
  }

def candidate0 (n : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(n))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(1310720)) % $(2)) * $(1310720)) + (((r0_z / $(2048)) % $(640)) * $(2048)) + (r0_z % $(2048))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
  }

def candidate0Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate0 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate0Execution

def candidate1 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  triton {
    r1_row = tl.arange($(rows))
    r1_col = tl.arange($(cols))
    r1_lane = tl.arange($(640))
    r1_left = tl.load($(input0_ptr) + ((((((r1_row[:, None] * $(640)) + r1_lane[None, :]) / $(640)) % $(256)) * $(640)) + (((r1_row[:, None] * $(640)) + r1_lane[None, :]) % $(640))), dtype=tl.bfloat16)
    r1_right = tl.load($(candidate_vmul_ptr) + (((r1_lane[:, None] % $(640)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_2_ptr) + ((r1_row[:, None] * $(cols)) + r1_col[None, :]), r1_value)
  }

def candidate1Execution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate1 rows cols).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate1Execution

def candidate2 (rows cols shift offset : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  triton {
    r2_row = tl.arange($(rows))
    r2_col = tl.arange($(cols))
    r2_lane = tl.arange($(640))
    r2_left = tl.load($(input0_ptr) + ((((((r2_row[:, None] * $(640)) + r2_lane[None, :] + $(shift)) / $(640)) % $(256)) * $(640)) + (((r2_row[:, None] * $(640)) + r2_lane[None, :] + $(shift)) % $(640))), dtype=tl.bfloat16)
    r2_right = tl.load($(candidate_vmul_ptr) + (((r2_lane[:, None] % $(640)) * $(2048)) + (r2_col[None, :] % $(2048)) + $(offset)), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_3_ptr) + ((r2_row[:, None] * $(cols)) + r2_col[None, :]), r2_value)
  }

def candidate2Execution (rest : Algebra Carrier) (rows cols shift offset : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate2 rows cols shift offset).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate2Execution

def candidate3 (n : Nat) : ComputeKernel :=
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.where(((r3_z / $(2048)) % $(256)) < $(128), tl.load($(candidate_vmm_2_ptr) + ((((((r3_z / $(2048)) % $(256)) - $(0)) % $(128)) * $(2048)) + (r3_z % $(2048))), dtype=tl.bfloat16), tl.load($(candidate_vmm_3_ptr) + ((((((r3_z / $(2048)) % $(256)) - $(128)) % $(128)) * $(2048)) + (r3_z % $(2048))), dtype=tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(candidate_vcat_1_ptr) + r3_z, r3_value)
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

def candidate4 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vcat_1_ptr : RegionName := "candidate_vcat_1"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vcat_1_ptr) + ((((z / $(2048)) % $(256)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate4Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate4 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate4Execution

theorem candidate_stages : candidateSource.surfaceBody =
    (candidate0 2621440).surfaceBody ++ ((candidate1 128 2048).surfaceBody ++ ((candidate2 128 2048 81920 1310720).surfaceBody ++ ((candidate3 524288).surfaceBody ++ ((candidate4 524288).surfaceBody)))) := by rfl
#axiomsClean candidate_stages

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem narrow_zero : FP.cast .bf16 .ieeeValue (FP.Value.zero .fp32) = positiveZero := by decide +kernel

theorem original0_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier)
    (parameters : ∀ k, Cell.read .bf16 (initial.mem "parameter0" k)=.inl paramTiny) (i : Fin n) :
    (original0Execution rest n initial).val.mem "vmul" i.val = Cell.mk .bf16 (.inl scaled) := by
  simp only [original0Execution]
  rw [dense_at n "vmul" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,parameters,cast_same,id_eq,literal_scale,cast_narrow_real,
    scale_narrow,model_mul16,param_scaled]
  try rfl

#axiomsClean original0_at

theorem original1_at_zero (rest : Algebra Carrier) (rows cols offset : Nat) (pr : 0<rows) (pc : 0<cols) (offsetBound : offset≤1310720)
    (initial : State Carrier)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl dataTiny)
    (weights : ∀ k : Fin 2621440, Cell.read .bf16 (initial.mem "vmul" k.val)=.inl scaled) :
    (original1Execution rest rows cols offset initial).val.mem "vmm_2" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  simp only [original1Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "vmm_2" _ _ 0 (Nat.mul_pos pr pc)]
  simp only [ofFloat,toFloat,data0,id_eq]
  have rightConst :
      (fun i : TileIndex [640,cols] => Cell.read .bf16 (initial.mem "vmul" ((((i.1.val % 640) * 2048) + (i.2.1.val % 2048) + offset)))) =
        (fun _ => (.inl scaled : Carrier)) := by
    funext i
    have inside : (((i.1.val % 640) * 2048) + (i.2.1.val % 2048) + offset) < 2621440 := by omega
    exact weights ⟨_,inside⟩
  have dotFact := congrArg (fun right : Values Carrier .bf16 [640,cols] =>
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (word rest))
      .bf16 .bf16 [] (m := rows) (k := 640) (n := cols)
      (fun _ => .inl dataTiny) right (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc))) rightConst
  have valueFact := dotFact.trans (constant_dx_dot rest (m := rows) (n := cols)
    (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc)))
  have cellFact := congrArg (fun x : Carrier => Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 x)) valueFact
  simpa only [cast_narrow,narrow_dx] using cellFact

#axiomsClean original1_at_zero

theorem original2_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original2Execution rest n initial).val.mem "vslice_backward" 0 = Cell.mk .bf16 (.inl positiveZero) := by
  simp only [original2Execution]
  rw [dense_at n "vslice_backward" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,numericLe,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.zero_sub,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean original2_at_zero

theorem original3_at_zero (rest : Algebra Carrier) (rows cols : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial : State Carrier)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl dataTiny)
    (weights : ∀ k : Fin 2621440, Cell.read .bf16 (initial.mem "vmul" k.val)=.inl scaled) :
    (original3Execution rest rows cols initial).val.mem "vmm_3" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  simp only [original3Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "vmm_3" _ _ 0 (Nat.mul_pos pr pc)]
  simp only [ofFloat,toFloat,data0,id_eq]
  have rightConst :
      (fun i : TileIndex [640,cols] => Cell.read .bf16 (initial.mem "vmul" ((((i.1.val % 640) * 2048) + (i.2.1.val % 2048))))) =
        (fun _ => (.inl scaled : Carrier)) := by
    funext i
    have inside : (((i.1.val % 640) * 2048) + (i.2.1.val % 2048)) < 2621440 := by omega
    exact weights ⟨_,inside⟩
  have dotFact := congrArg (fun right : Values Carrier .bf16 [640,cols] =>
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (word rest))
      .bf16 .bf16 [] (m := rows) (k := 640) (n := cols)
      (fun _ => .inl dataTiny) right (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc))) rightConst
  have valueFact := dotFact.trans (constant_dx_dot rest (m := rows) (n := cols)
    (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc)))
  have cellFact := congrArg (fun x : Carrier => Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 x)) valueFact
  simpa only [cast_narrow,narrow_dx] using cellFact

#axiomsClean original3_at_zero

theorem original4_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original4Execution rest n initial).val.mem "vslice_backward_1" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vmm_3" 0))) := by
  simp only [original4Execution]
  rw [dense_at n "vslice_backward_1" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,numericLe,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.zero_sub,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean original4_at_zero

theorem original5_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original5Execution rest n initial).val.mem "vadd" 0 = Cell.mk .bf16 ((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "vslice_backward" 0)) (Cell.read .bf16 (initial.mem "vslice_backward_1" 0))) := by
  simp only [original5Execution]
  rw [dense_at n "vadd" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,numericLe,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.zero_sub,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean original5_at_zero

theorem original6_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original6Execution rest n initial).val.mem "out" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vadd" 0))) := by
  simp only [original6Execution]
  rw [dense_at n "out" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,numericLe,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.zero_sub,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean original6_at_zero

theorem candidate0_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier)
    (parameters : ∀ k, Cell.read .bf16 (initial.mem "parameter0" k)=.inl paramTiny) (i : Fin n) :
    (candidate0Execution rest n initial).val.mem "candidate_vmul" i.val = Cell.mk .bf16 (.inl scaled) := by
  simp only [candidate0Execution]
  rw [dense_at n "candidate_vmul" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,parameters,cast_same,id_eq,literal_scale,cast_narrow_real,
    scale_narrow,model_mul16,param_scaled]
  try rfl

#axiomsClean candidate0_at

theorem candidate1_at_zero (rest : Algebra Carrier) (rows cols : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial : State Carrier)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl dataTiny)
    (weights : ∀ k : Fin 2621440, Cell.read .bf16 (initial.mem "candidate_vmul" k.val)=.inl scaled) :
    (candidate1Execution rest rows cols initial).val.mem "candidate_vmm_2" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  simp only [candidate1Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "candidate_vmm_2" _ _ 0 (Nat.mul_pos pr pc)]
  simp only [ofFloat,toFloat,data0,id_eq]
  have rightConst :
      (fun i : TileIndex [640,cols] => Cell.read .bf16 (initial.mem "candidate_vmul" ((((i.1.val % 640) * 2048) + (i.2.1.val % 2048))))) =
        (fun _ => (.inl scaled : Carrier)) := by
    funext i
    have inside : (((i.1.val % 640) * 2048) + (i.2.1.val % 2048)) < 2621440 := by omega
    exact weights ⟨_,inside⟩
  have dotFact := congrArg (fun right : Values Carrier .bf16 [640,cols] =>
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (word rest))
      .bf16 .bf16 [] (m := rows) (k := 640) (n := cols)
      (fun _ => .inl dataTiny) right (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc))) rightConst
  have valueFact := dotFact.trans (constant_dx_dot rest (m := rows) (n := cols)
    (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc)))
  have cellFact := congrArg (fun x : Carrier => Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 x)) valueFact
  simpa only [cast_narrow,narrow_dx] using cellFact

#axiomsClean candidate1_at_zero

theorem candidate2_at_zero (rest : Algebra Carrier) (rows cols shift offset : Nat) (pr : 0<rows) (pc : 0<cols) (offsetBound : offset≤1310720)
    (initial : State Carrier)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl dataTiny)
    (weights : ∀ k : Fin 2621440, Cell.read .bf16 (initial.mem "candidate_vmul" k.val)=.inl scaled) :
    (candidate2Execution rest rows cols shift offset initial).val.mem "candidate_vmm_3" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  simp only [candidate2Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "candidate_vmm_3" _ _ 0 (Nat.mul_pos pr pc)]
  simp only [ofFloat,toFloat,data0,id_eq]
  have rightConst :
      (fun i : TileIndex [640,cols] => Cell.read .bf16 (initial.mem "candidate_vmul" ((((i.1.val % 640) * 2048) + (i.2.1.val % 2048) + offset)))) =
        (fun _ => (.inl scaled : Carrier)) := by
    funext i
    have inside : (((i.1.val % 640) * 2048) + (i.2.1.val % 2048) + offset) < 2621440 := by omega
    exact weights ⟨_,inside⟩
  have dotFact := congrArg (fun right : Values Carrier .bf16 [640,cols] =>
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (word rest))
      .bf16 .bf16 [] (m := rows) (k := 640) (n := cols)
      (fun _ => .inl dataTiny) right (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc))) rightConst
  have valueFact := dotFact.trans (constant_dx_dot rest (m := rows) (n := cols)
    (FP.DenseTile.matrixIndex rows cols 0 (Nat.mul_pos pr pc)))
  have cellFact := congrArg (fun x : Carrier => Cell.mk .bf16 ((model rest).cast none .fp32 .bf16 x)) valueFact
  simpa only [cast_narrow,narrow_dx] using cellFact

#axiomsClean candidate2_at_zero

theorem candidate3_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate3Execution rest n initial).val.mem "candidate_vcat_1" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vmm_2" 0))) := by
  simp only [candidate3Execution]
  rw [dense_at n "candidate_vcat_1" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,numericLe,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.zero_sub,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean candidate3_at_zero

theorem candidate4_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate4Execution rest n initial).val.mem "out" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vcat_1" 0))) := by
  simp only [candidate4Execution]
  rw [dense_at n "out" _ _ 0 positive]
  simp only [ofFloat,toFloat,cast_same,id_eq,numeric,bop,numericEq,numericLt,numericLe,natLt,natLe,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,
    Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.zero_sub,
    literal_zero,cast_narrow_real,narrow_zero]
  try norm_num
  try simp only [literal_zero,cast_narrow_real,narrow_zero]
  try rfl

#axiomsClean candidate4_at_zero

#axiomsClean narrow_zero
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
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
  s6 : State Carrier
  h0 : run (model rest) (original0 2621440).surfaceBody initial = some s0
  h1 : run (model rest) (original1 128 2048 1310720).surfaceBody s0 = some s1
  h2 : run (model rest) (original2 524288).surfaceBody s1 = some s2
  h3 : run (model rest) (original3 128 2048).surfaceBody s2 = some s3
  h4 : run (model rest) (original4 524288).surfaceBody s3 = some s4
  h5 : run (model rest) (original5 524288).surfaceBody s4 = some s5
  h6 : run (model rest) (original6 524288).surfaceBody s5 = some s6

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest 2621440 initial
  obtain ⟨s1,h1⟩ := original1Execution rest 128 2048 1310720 s0
  obtain ⟨s2,h2⟩ := original2Execution rest 524288 s1
  obtain ⟨s3,h3⟩ := original3Execution rest 128 2048 s2
  obtain ⟨s4,h4⟩ := original4Execution rest 524288 s3
  obtain ⟨s5,h5⟩ := original5Execution rest 524288 s4
  obtain ⟨s6,h6⟩ := original6Execution rest 524288 s5
  exact ⟨s0,s1,s2,s3,s4,s5,s6,h0,h1,h2,h3,h4,h5,h6⟩

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : OriginalTrace rest initial) :
    run (model rest) originalSource.surfaceBody initial = some t.s6 := by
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
  rw [run_append,t.h5]
  simp only [Option.bind_some]
  exact t.h6

theorem original0_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original0 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vmul" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest n initial).property)
  rw [same]
  simp only [original0Execution]
  exact dense_frame n "vmul" _ _ q offset' outside
#axiomsClean original0_frame_run

theorem original1_frame_run (rest : Algebra Carrier) (rows cols offset : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original1 rows cols offset).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vmm_2" ∨ rows*cols≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original1Execution rest rows cols offset initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest rows cols offset initial).property)
  rw [same]
  simp only [original1Execution]
  exact FP.DenseTile.matrix_frame rows cols "vmm_2" _ _ q offset' outside
#axiomsClean original1_frame_run

theorem original2_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vslice_backward" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest n initial).property)
  rw [same]
  simp only [original2Execution]
  exact dense_frame n "vslice_backward" _ _ q offset' outside
#axiomsClean original2_frame_run

theorem original3_frame_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 rows cols).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vmm_3" ∨ rows*cols≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original3Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest rows cols initial).property)
  rw [same]
  simp only [original3Execution]
  exact FP.DenseTile.matrix_frame rows cols "vmm_3" _ _ q offset' outside
#axiomsClean original3_frame_run

theorem original4_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original4 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vslice_backward_1" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest n initial).property)
  rw [same]
  simp only [original4Execution]
  exact dense_frame n "vslice_backward_1" _ _ q offset' outside
#axiomsClean original4_frame_run

theorem original5_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original5 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vadd" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest n initial).property)
  rw [same]
  simp only [original5Execution]
  exact dense_frame n "vadd" _ _ q offset' outside
#axiomsClean original5_frame_run

theorem original6_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original6 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"out" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original6Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original6Execution rest n initial).property)
  rw [same]
  simp only [original6Execution]
  exact dense_frame n "out" _ _ q offset' outside
#axiomsClean original6_frame_run

#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  h0 : run (model rest) (candidate0 2621440).surfaceBody initial = some s0
  h1 : run (model rest) (candidate1 128 2048).surfaceBody s0 = some s1
  h2 : run (model rest) (candidate2 128 2048 81920 1310720).surfaceBody s1 = some s2
  h3 : run (model rest) (candidate3 524288).surfaceBody s2 = some s3
  h4 : run (model rest) (candidate4 524288).surfaceBody s3 = some s4

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution rest 2621440 initial
  obtain ⟨s1,h1⟩ := candidate1Execution rest 128 2048 s0
  obtain ⟨s2,h2⟩ := candidate2Execution rest 128 2048 81920 1310720 s1
  obtain ⟨s3,h3⟩ := candidate3Execution rest 524288 s2
  obtain ⟨s4,h4⟩ := candidate4Execution rest 524288 s3
  exact ⟨s0,s1,s2,s3,s4,h0,h1,h2,h3,h4⟩

theorem candidate_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : CandidateTrace rest initial) :
    run (model rest) candidateSource.surfaceBody initial = some t.s4 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  rw [run_append,t.h3]
  simp only [Option.bind_some]
  exact t.h4

theorem candidate0_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"candidate_vmul" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest n initial).property)
  rw [same]
  simp only [candidate0Execution]
  exact dense_frame n "candidate_vmul" _ _ q offset' outside
#axiomsClean candidate0_frame_run

theorem candidate1_frame_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 rows cols).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"candidate_vmm_2" ∨ rows*cols≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate1Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest rows cols initial).property)
  rw [same]
  simp only [candidate1Execution]
  exact FP.DenseTile.matrix_frame rows cols "candidate_vmm_2" _ _ q offset' outside
#axiomsClean candidate1_frame_run

theorem candidate2_frame_run (rest : Algebra Carrier) (rows cols shift offset : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 rows cols shift offset).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"candidate_vmm_3" ∨ rows*cols≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate2Execution rest rows cols shift offset initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest rows cols shift offset initial).property)
  rw [same]
  simp only [candidate2Execution]
  exact FP.DenseTile.matrix_frame rows cols "candidate_vmm_3" _ _ q offset' outside
#axiomsClean candidate2_frame_run

theorem candidate3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"candidate_vcat_1" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  simp only [candidate3Execution]
  exact dense_frame n "candidate_vcat_1" _ _ q offset' outside
#axiomsClean candidate3_frame_run

theorem candidate4_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate4 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"out" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate4Execution rest n initial).property)
  rw [same]
  simp only [candidate4Execution]
  exact dense_frame n "out" _ _ q offset' outside
#axiomsClean candidate4_frame_run

#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original0_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original0 n).surfaceBody initial = some final)
    (parameters : ∀ k, Cell.read .bf16 (initial.mem "parameter0" k)=.inl paramTiny) (i : Fin n) :
    final.mem "vmul" i.val = Cell.mk .bf16 (.inl scaled) := by
  have same : final=(original0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest n initial).property)
  rw [same]
  exact original0_at rest n initial parameters i

theorem original1_at_run (rest : Algebra Carrier) (rows cols offset : Nat) (pr : 0<rows) (pc : 0<cols) (offsetBound : offset≤1310720)
    (initial final : State Carrier) (executed : run (model rest) (original1 rows cols offset).surfaceBody initial = some final)
     (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl dataTiny)
    (weights : ∀ k : Fin 2621440, Cell.read .bf16 (initial.mem "vmul" k.val)=.inl scaled) : final.mem "vmm_2" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  have same : final=(original1Execution rest rows cols offset initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest rows cols offset initial).property)
  rw [same]
  exact original1_at_zero rest rows cols offset pr pc offsetBound initial data0 weights

theorem original2_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (original2 n).surfaceBody initial = some final)
     : final.mem "vslice_backward" 0 = Cell.mk .bf16 (.inl positiveZero) := by
  have same : final=(original2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest n initial).property)
  rw [same]
  exact original2_at_zero rest n positive initial

theorem original3_at_run (rest : Algebra Carrier) (rows cols : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial final : State Carrier) (executed : run (model rest) (original3 rows cols).surfaceBody initial = some final)
     (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl dataTiny)
    (weights : ∀ k : Fin 2621440, Cell.read .bf16 (initial.mem "vmul" k.val)=.inl scaled) : final.mem "vmm_3" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  have same : final=(original3Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest rows cols initial).property)
  rw [same]
  exact original3_at_zero rest rows cols pr pc initial data0 weights

theorem original4_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (original4 n).surfaceBody initial = some final)
     : final.mem "vslice_backward_1" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vmm_3" 0))) := by
  have same : final=(original4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest n initial).property)
  rw [same]
  exact original4_at_zero rest n positive initial

theorem original5_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (original5 n).surfaceBody initial = some final)
     : final.mem "vadd" 0 = Cell.mk .bf16 ((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "vslice_backward" 0)) (Cell.read .bf16 (initial.mem "vslice_backward_1" 0))) := by
  have same : final=(original5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest n initial).property)
  rw [same]
  exact original5_at_zero rest n positive initial

theorem original6_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (original6 n).surfaceBody initial = some final)
     : final.mem "out" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vadd" 0))) := by
  have same : final=(original6Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original6Execution rest n initial).property)
  rw [same]
  exact original6_at_zero rest n positive initial

theorem candidate0_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 n).surfaceBody initial = some final)
    (parameters : ∀ k, Cell.read .bf16 (initial.mem "parameter0" k)=.inl paramTiny) (i : Fin n) :
    final.mem "candidate_vmul" i.val = Cell.mk .bf16 (.inl scaled) := by
  have same : final=(candidate0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest n initial).property)
  rw [same]
  exact candidate0_at rest n initial parameters i

theorem candidate1_at_run (rest : Algebra Carrier) (rows cols : Nat) (pr : 0<rows) (pc : 0<cols)
    (initial final : State Carrier) (executed : run (model rest) (candidate1 rows cols).surfaceBody initial = some final)
     (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl dataTiny)
    (weights : ∀ k : Fin 2621440, Cell.read .bf16 (initial.mem "candidate_vmul" k.val)=.inl scaled) : final.mem "candidate_vmm_2" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  have same : final=(candidate1Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest rows cols initial).property)
  rw [same]
  exact candidate1_at_zero rest rows cols pr pc initial data0 weights

theorem candidate2_at_run (rest : Algebra Carrier) (rows cols shift offset : Nat) (pr : 0<rows) (pc : 0<cols) (offsetBound : offset≤1310720)
    (initial final : State Carrier) (executed : run (model rest) (candidate2 rows cols shift offset).surfaceBody initial = some final)
     (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl dataTiny)
    (weights : ∀ k : Fin 2621440, Cell.read .bf16 (initial.mem "candidate_vmul" k.val)=.inl scaled) : final.mem "candidate_vmm_3" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  have same : final=(candidate2Execution rest rows cols shift offset initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest rows cols shift offset initial).property)
  rw [same]
  exact candidate2_at_zero rest rows cols shift offset pr pc offsetBound initial data0 weights

theorem candidate3_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (candidate3 n).surfaceBody initial = some final)
     : final.mem "candidate_vcat_1" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vmm_2" 0))) := by
  have same : final=(candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  exact candidate3_at_zero rest n positive initial

theorem candidate4_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n)
    (initial final : State Carrier) (executed : run (model rest) (candidate4 n).surfaceBody initial = some final)
     : final.mem "out" 0 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vcat_1" 0))) := by
  have same : final=(candidate4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate4Execution rest n initial).property)
  rw [same]
  exact candidate4_at_zero rest n positive initial

theorem original_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (parameters : ∀ k, Cell.read .bf16 (initial.mem "parameter0" k)=.inl paramTiny)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl dataTiny)
    (t : OriginalTrace rest initial) : t.s6.mem "out" 0 = Cell.mk .bf16 (.inl positiveZero) := by
  have weights0 : ∀ k : Fin 2621440, Cell.read .bf16 (t.s0.mem "vmul" k.val)=.inl scaled := by
    intro k
    rw [original0_at_run rest 2621440 initial t.s0 t.h0 parameters k]
    simp only [Cell.read_same]
  have weights2 : ∀ k : Fin 2621440, Cell.read .bf16 (t.s2.mem "vmul" k.val)=.inl scaled := by
    intro k
    rw [original2_frame_run rest 524288 t.s1 t.s2 t.h2 "vmul" k.val (Or.inl (by decide)),
      original1_frame_run rest 128 2048 1310720 t.s0 t.s1 t.h1 "vmul" k.val (Or.inl (by decide))]
    exact weights0 k
  have data2 : ∀ k, Cell.read .bf16 (t.s2.mem "input0" k)=.inl dataTiny := by
    intro k
    rw [original2_frame_run rest 524288 t.s1 t.s2 t.h2 "input0" k (Or.inl (by decide)),
      original1_frame_run rest 128 2048 1310720 t.s0 t.s1 t.h1 "input0" k (Or.inl (by decide)),
      original0_frame_run rest 2621440 initial t.s0 t.h0 "input0" k (Or.inl (by decide))]
    exact data0 k
  have v2 : t.s2.mem "vslice_backward" 0 = Cell.mk .bf16 (.inl positiveZero) :=
    original2_at_run rest 524288 (by decide) t.s1 t.s2 t.h2
  have v3 : t.s3.mem "vmm_3" 0 = Cell.mk .bf16 (.inl negativeZero) :=
    original3_at_run rest 128 2048 (by decide) (by decide) t.s2 t.s3 t.h3 data2 weights2
  have v4 : t.s4.mem "vslice_backward_1" 0 = Cell.mk .bf16 (.inl negativeZero) := by
    rw [original4_at_run rest 524288 (by decide) t.s3 t.s4 t.h4,v3]
    simp only [Cell.read_same]
  have v5 : t.s5.mem "vadd" 0 = Cell.mk .bf16 (.inl positiveZero) := by
    rw [original5_at_run rest 524288 (by decide) t.s4 t.s5 t.h5]
    rw [original4_frame_run rest 524288 t.s3 t.s4 t.h4 "vslice_backward" 0 (Or.inl (by decide)),
      original3_frame_run rest 128 2048 t.s2 t.s3 t.h3 "vslice_backward" 0 (Or.inl (by decide))]
    simp only [v2,v4,Cell.read_same,model_add16,pad_left]
  rw [original6_at_run rest 524288 (by decide) t.s5 t.s6 t.h6,v5]
  simp only [Cell.read_same]

theorem candidate_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (parameters : ∀ k, Cell.read .bf16 (initial.mem "parameter0" k)=.inl paramTiny)
    (data0 : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl dataTiny)
    (t : CandidateTrace rest initial) : t.s4.mem "out" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  have weights0 : ∀ k : Fin 2621440, Cell.read .bf16 (t.s0.mem "candidate_vmul" k.val)=.inl scaled := by
    intro k
    rw [candidate0_at_run rest 2621440 initial t.s0 t.h0 parameters k]
    simp only [Cell.read_same]
  have data' : ∀ k, Cell.read .bf16 (t.s0.mem "input0" k)=.inl dataTiny := by
    intro k
    rw [candidate0_frame_run rest 2621440 initial t.s0 t.h0 "input0" k (Or.inl (by decide))]
    exact data0 k
  have v1 : t.s1.mem "candidate_vmm_2" 0 = Cell.mk .bf16 (.inl negativeZero) :=
    candidate1_at_run rest 128 2048 (by decide) (by decide) t.s0 t.s1 t.h1 data' weights0
  have v3 : t.s3.mem "candidate_vcat_1" 0 = Cell.mk .bf16 (.inl negativeZero) := by
    rw [candidate3_at_run rest 524288 (by decide) t.s2 t.s3 t.h3]
    rw [candidate2_frame_run rest 128 2048 81920 1310720 t.s1 t.s2 t.h2 "candidate_vmm_2" 0 (Or.inl (by decide)),v1]
    simp only [Cell.read_same]
  rw [candidate4_at_run rest 524288 (by decide) t.s3 t.s4 t.h4,v3]
  simp only [Cell.read_same]

#axiomsClean original0_at_run

#axiomsClean original1_at_run

#axiomsClean original2_at_run

#axiomsClean original3_at_run

#axiomsClean original4_at_run

#axiomsClean original5_at_run

#axiomsClean original6_at_run

#axiomsClean original_trace_output

#axiomsClean candidate0_at_run

#axiomsClean candidate1_at_run

#axiomsClean candidate2_at_run

#axiomsClean candidate3_at_run

#axiomsClean candidate4_at_run

#axiomsClean candidate_trace_output

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original0_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 2621440≤bounds "parameter0")
    (hw : n≤bounds "vmul") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original0 n).surfaceBody initial := by
  simp [original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "parameter0" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original1_safe (rest : Algebra Carrier) (rows cols offset : Nat) (offsetBound : offset≤1310720)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input0") (hr1 : 2621440≤bounds "vmul")
    (hw : rows*cols≤bounds "vmm_2") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original1 rows cols offset).surfaceBody initial := by
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : ((((i.val + 128) % 256) * 640) + (k.val % 640)) < bounds "input0" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 640) * 2048) + (k.val % 2048) + offset) < bounds "vmul" := by omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem original2_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 262144≤bounds "vmm_2")
    (hw : n≤bounds "vslice_backward") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original2 n).surfaceBody initial := by
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((((i.val / 2048) % 256) - 128) % 128) * 2048) + (i.val % 2048)) < bounds "vmm_2" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original3_safe (rest : Algebra Carrier) (rows cols : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input0") (hr1 : 2621440≤bounds "vmul")
    (hw : rows*cols≤bounds "vmm_3") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original3 rows cols).surfaceBody initial := by
  simp [original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : (((i.val % 256) * 640) + (k.val % 640)) < bounds "input0" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 640) * 2048) + (k.val % 2048)) < bounds "vmul" := by omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem original4_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 262144≤bounds "vmm_3")
    (hw : n≤bounds "vslice_backward_1") (initial : State Carrier) :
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
    have addressBound : ((((((i.val / 2048) % 256) - 0) % 128) * 2048) + (i.val % 2048)) < bounds "vmm_3" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original5_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 524288≤bounds "vslice_backward") (hr1 : 524288≤bounds "vslice_backward_1")
    (hw : n≤bounds "vadd") (initial : State Carrier) :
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
    have addressBound : ((((i.val / 2048) % 256) * 2048) + (i.val % 2048)) < bounds "vslice_backward" := by omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 2048) % 256) * 2048) + (i.val % 2048)) < bounds "vslice_backward_1" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original6_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 524288≤bounds "vadd")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original6 n).surfaceBody initial := by
  simp [original6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 256) * 2048) + (i.val % 2048)) < bounds "vadd" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem candidate0_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 2621440≤bounds "parameter0")
    (hw : n≤bounds "candidate_vmul") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate0 n).surfaceBody initial := by
  simp [candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "parameter0" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem candidate1_safe (rest : Algebra Carrier) (rows cols : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input0") (hr1 : 2621440≤bounds "candidate_vmul")
    (hw : rows*cols≤bounds "candidate_vmm_2") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate1 rows cols).surfaceBody initial := by
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : ((((((i.val * 640) + k.val) / 640) % 256) * 640) + (((i.val * 640) + k.val) % 640)) < bounds "input0" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 640) * 2048) + (k.val % 2048)) < bounds "candidate_vmul" := by omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem candidate2_safe (rest : Algebra Carrier) (rows cols shift offset : Nat) (offsetBound : offset≤1310720)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input0") (hr1 : 2621440≤bounds "candidate_vmul")
    (hw : rows*cols≤bounds "candidate_vmm_3") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate2 rows cols shift offset).surfaceBody initial := by
  simp [candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : ((((((i.val * 640) + k.val + shift) / 640) % 256) * 640) + (((i.val * 640) + k.val + shift) % 640)) < bounds "input0" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 640) * 2048) + (k.val % 2048) + offset) < bounds "candidate_vmul" := by omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem candidate3_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 262144≤bounds "candidate_vmm_2") (hr1 : 262144≤bounds "candidate_vmm_3")
    (hw : n≤bounds "candidate_vcat_1") (initial : State Carrier) :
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
    have addressBound : ((((((i.val / 2048) % 256) - 0) % 128) * 2048) + (i.val % 2048)) < bounds "candidate_vmm_2" := by omega
    simpa using addressBound
  · intro i
    have addressBound : ((((((i.val / 2048) % 256) - 128) % 128) * 2048) + (i.val % 2048)) < bounds "candidate_vmm_3" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem candidate4_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 524288≤bounds "candidate_vcat_1")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate4 n).surfaceBody initial := by
  simp [candidate4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 256) * 2048) + (i.val % 2048)) < bounds "candidate_vcat_1" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (h0 : 2621440≤bounds "parameter0")
    (h1 : 163840≤bounds "input0")
    (h2 : 2621440≤bounds "vmul")
    (h3 : 262144≤bounds "vmm_2")
    (h4 : 524288≤bounds "vslice_backward")
    (h5 : 262144≤bounds "vmm_3")
    (h6 : 524288≤bounds "vslice_backward_1")
    (h7 : 524288≤bounds "vadd")
    (h8 : 524288≤bounds "out")
    (initial : State Carrier) (t : OriginalTrace rest initial) :
    Safety.traceSafeList (model rest) bounds originalSource.surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe rest 2621440 bounds h0 h2 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe rest 128 2048 1310720 (by decide) bounds h1 h2 h3 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe rest 524288 bounds h3 h4 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨original3_safe rest 128 2048 bounds h1 h2 h5 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨original4_safe rest 524288 bounds h5 h6 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨original5_safe rest 524288 bounds h4 h6 h7 t.s4,?_⟩
  intro z5 hz5
  have eq5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  exact original6_safe rest 524288 bounds h7 h8 t.s5

theorem candidate_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (h0 : 2621440≤bounds "parameter0")
    (h1 : 163840≤bounds "input0")
    (h2 : 2621440≤bounds "candidate_vmul")
    (h3 : 262144≤bounds "candidate_vmm_2")
    (h4 : 262144≤bounds "candidate_vmm_3")
    (h5 : 524288≤bounds "candidate_vcat_1")
    (h6 : 524288≤bounds "out")
    (initial : State Carrier) (t : CandidateTrace rest initial) :
    Safety.traceSafeList (model rest) bounds candidateSource.surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe rest 2621440 bounds h0 h2 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe rest 128 2048 bounds h1 h2 h3 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe rest 128 2048 81920 1310720 (by decide) bounds h1 h2 h4 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨candidate3_safe rest 524288 bounds h3 h4 h5 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  exact candidate4_safe rest 524288 bounds h5 h6 t.s3

#axiomsClean original0_safe

#axiomsClean original1_safe

#axiomsClean original2_safe

#axiomsClean original3_safe

#axiomsClean original4_safe

#axiomsClean original5_safe

#axiomsClean original6_safe

#axiomsClean original_trace_safe

#axiomsClean candidate0_safe

#axiomsClean candidate1_safe

#axiomsClean candidate2_safe

#axiomsClean candidate3_safe

#axiomsClean candidate4_safe

#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource else originalSource
abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.admissible α

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io Carrier) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.bf16]

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun _ => .inl paramTiny
  · exact fun _ => .inl dataTiny

def witnessState : State Carrier where
  mem := fun region _ => Cell.mk .bf16 (if region="parameter0" then .inl paramTiny else .inl dataTiny)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def witnessBounds (region : RegionName) : Nat :=
  if region ∈ (io Carrier).buffers then
    if region ∈ (["parameter0","vmul","candidate_vmul"] : List RegionName) then 2621440 else
    if region="input0" then 163840 else
    if region ∈ (["vmm_2","vmm_3","candidate_vmm_2","candidate_vmm_3"] : List RegionName) then 262144 else 524288
  else 0

theorem witness_admissible : admissible witnessVals := by trivial

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro region outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [2621440] at j
      change TileShape.linearIndex [2621440] j < witnessBounds "parameter0"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
    · change TileIndex [163840] at j
      change TileShape.linearIndex [163840] j < witnessBounds "input0"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
  · intro o j active
    fin_cases o
    change TileIndex [524288] at j
    change TileShape.linearIndex [524288] j < witnessBounds "out"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
  · intro k j active
    fin_cases k
    · change TileIndex [2621440] at j
      change TileShape.linearIndex [2621440] j < witnessBounds "vmul"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vmm_2"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
    · change TileIndex [524288] at j
      change TileShape.linearIndex [524288] j < witnessBounds "vslice_backward"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "vmm_3"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
    · change TileIndex [524288] at j
      change TileShape.linearIndex [524288] j < witnessBounds "vslice_backward_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
    · change TileIndex [524288] at j
      change TileShape.linearIndex [524288] j < witnessBounds "vadd"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
    · change TileIndex [2621440] at j
      change TileShape.linearIndex [2621440] j < witnessBounds "candidate_vmul"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vmm_2"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
    · change TileIndex [262144] at j
      change TileShape.linearIndex [262144] j < witnessBounds "candidate_vmm_3"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt
    · change TileIndex [524288] at j
      change TileShape.linearIndex [524288] j < witnessBounds "candidate_vcat_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core] using j.1.isLt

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
  · exact original_trace_safe rest witnessBounds (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) _ (originalTrace rest _)
  · exact candidate_trace_safe rest witnessBounds (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core]) _ (candidateTrace rest _)

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
    runSchedule [{kernel := source Bool.false,backend := model rest,pids := fun _ => 0}] witnessState = some left ∧
    runSchedule [{kernel := source Bool.true,backend := model rest,pids := fun _ => 0}] witnessState = some right ∧
    left.mem "out" 0 = Cell.mk .bf16 (.inl positiveZero) ∧ right.mem "out" 0 = Cell.mk .bf16 (.inl negativeZero) := by
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial witnessState
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest seed) := ⟨originalTrace rest seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest seed) := ⟨candidateTrace rest seed⟩
  have parameters : ∀ k, Cell.read .bf16 (seed.mem "parameter0" k)=.inl paramTiny := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  have data0 : ∀ k, Cell.read .bf16 (seed.mem "input0" k)=.inl dataTiny := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  refine ⟨left.s6,right.s4,?_,?_,original_trace_output rest seed parameters data0 left,
    candidate_trace_output rest seed parameters data0 right⟩
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using original_trace_run rest seed left
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using candidate_trace_run rest seed right

#axiomsClean witness_admissible
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean output_distinct
#axiomsClean witness_safe
#axiomsClean witness_outputs
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph


namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_wgrad.SourceGraph.WordDot
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
open scoped VeriTile.Spec

/-- Every BF16 parameter0 cell is 2^-70 and input0 cell is -2^-70. The
source BF16 scaling and ordered FP32 dot have certified word results, and the
dots narrow to BF16 negative zero. Both complete source programs run safely.
The padding/add graph writes positive zero at output zero; concatenation keeps
negative zero. This strict stored-word software-model counterexample does not
reject a two-gates numerical admission or assert native backend conformance. -/
refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _ => True) domain ≡[R]
      pipeline rest Bool.true (fun _ => True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  have observation := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv (pipeline rest Bool.false (fun _ => True) domain)
    (pipeline rest Bool.true (fun _ => True) domain) R equivalent witnessVals
    ⟨witness_admissible,trivial⟩ witnessBounds witness_in_bounds witnessState witness_input_cells
  change VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe (pipeline rest Bool.false (fun _ => True) domain) witnessVals witnessState =
    VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe (pipeline rest Bool.true (fun _ => True) domain) witnessVals witnessState at observation
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,pipeline,leftRun,rightRun,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (⟨0,by decide⟩ : Fin 1))
    ((⟨0,by decide⟩ : Fin 524288),PUnit.unit)
  simp only [io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.IO.core,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0)) = some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells

#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_dx.SourceGraph