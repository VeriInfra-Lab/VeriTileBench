import bench.pretrain_kernels.tasks.local_router_gating_batch_invariant.IO
import bench.pretrain_kernels.tasks.local_triton_router_cast.Proofs.FP.Graph
import bench.pretrain_kernels.tasks.local_router_gating_batch_invariant.Kernels

namespace VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph
open VeriTile Triton FP.Structural
abbrev model {α : Type} (M : Algebra α) : Algebra α :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M
end VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph


namespace VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.Index
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem two_blocks (half width row col : Nat) (hp : 0<half) (wp : 0<width)
    (hr : row<2*half) (hc : col<width) :
    (((row*width+col)/(half*width))%2)*(half*width)+(row%half)*width+col = row*width+col := by
  have rowDivision : (row*width+col)/width=row := by
    rw [Nat.mul_comm row width,Nat.mul_add_div wp,Nat.div_eq_of_lt hc,Nat.add_zero]
  have blockDivision : (row*width+col)/(half*width)=row/half := by
    rw [Nat.mul_comm half width,←Nat.div_div_eq_div_mul,rowDivision]
  have blockBound : row/half<2 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [Nat.mul_comm] using hr)
  rw [blockDivision,Nat.mod_eq_of_lt blockBound]
  calc
    row/half*(half*width)+(row%half)*width+col = (row/half*half+row%half)*width+col := by ring
    _ = row*width+col := by
      have whole : row/half*half+row%half=row := by
        simpa only [Nat.mul_comm] using Nat.div_add_mod row half
      rw [whole]

theorem original_input_index (half width z : Nat) (hp : 0<half) (wp : 0<width) :
    (((((z/width)%(2*half))*width+z%width)/(half*width))%2)*(half*width)+
      (((z/width)%(2*half))%half)*width+z%width =
    ((z/width)%(2*half))*width+z%width := by
  exact two_blocks half width _ _ hp wp (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ wp)

theorem candidate_input_index (half width : Nat) (hp : 0<half) (wp : 0<width)
    (row : Fin (2*half)) (lane : Fin width) :
    ((((((row.val*width+lane.val)/width)%(2*half))*width+(row.val*width+lane.val)%width)/(half*width))%2)*(half*width)+
      ((((row.val*width+lane.val)/width)%(2*half))%half)*width+(row.val*width+lane.val)%width =
    (row.val%(2*half))*width+lane.val%width := by
  rw [original_input_index half width _ hp wp]
  rw [Nat.mul_comm row.val width,Nat.mul_add_div wp,Nat.div_eq_of_lt lane.isLt,Nat.add_zero]
  rw [Nat.mod_eq_of_lt row.isLt,Nat.mod_eq_of_lt lane.isLt]
  rw [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_eq_of_lt lane.isLt]
  rw [Nat.mul_comm,Nat.mod_eq_of_lt lane.isLt]

theorem original_input_index_normalized (half width z : Nat) (hp : 0<half) (wp : 0<width) :
    (((((z/width)%(2*half))*width+z%width)/(half*width))%2)*(half*width)+
      ((z/width)%half)*width+z%width =
    ((z/width)%(2*half))*width+z%width := by
  simpa only [Nat.mod_mul_left_mod] using original_input_index half width z hp wp

theorem candidate_input_index_normalized (half width : Nat) (hp : 0<half) (wp : 0<width)
    (row : Fin (2*half)) (lane : Fin width) :
    ((((((row.val*width+lane.val)/width)%(2*half))*width+lane.val%width)/(half*width))%2)*(half*width)+
      (((row.val*width+lane.val)/width)%half)*width+lane.val%width =
    (row.val%(2*half))*width+lane.val%width := by
  simpa only [Nat.mod_mul_left_mod,Nat.add_mod,Nat.mul_mod_left,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod] using
    candidate_input_index half width hp wp row lane

#axiomsClean original_input_index_normalized
#axiomsClean candidate_input_index_normalized

#axiomsClean two_blocks
#axiomsClean original_input_index
#axiomsClean candidate_input_index
end
end VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.Index

namespace VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false


def originalSource (half cols width : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vmm_ptr : RegionName := "vmm"
  triton {
    r0_z = tl.arange($(cols*width))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(width)) % $(cols)) * $(width)) + (r0_z % $(width))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(cols*width)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(2*half*width))
    r1_value = tl.load($(input0_ptr) + ((((((((r1_z / $(width)) % $(2*half)) * $(width)) + (r1_z % $(width))) / $(half*width)) % $(2)) * $(half*width)) + ((((r1_z / $(width)) % $(2*half)) % $(half)) * $(width)) + (r1_z % $(width))), dtype=tl.bfloat16)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(2*half*width)])
    tl.store($(vto_copy_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(cols*width))
    r2_value = tl.load($(vmul_ptr) + ((((r2_z / $(width)) % $(cols)) * $(width)) + (r2_z % $(width))), dtype=tl.bfloat16)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(cols*width)])
    tl.store($(vto_copy_1_ptr) + r2_z, r2_value)
    r3_row = tl.arange($(2*half))
    r3_col = tl.arange($(cols))
    r3_lane = tl.arange($(width))
    r3_left = tl.load($(vto_copy_ptr) + (((r3_row[:, None] % $(2*half)) * $(width)) + (r3_lane[None, :] % $(width))), dtype=tl.float32)
    r3_right = tl.load($(vto_copy_1_ptr) + (((r3_col[None, :] % $(cols)) * $(width)) + (r3_lane[:, None] % $(width))), dtype=tl.float32)
    r3_value = tl.dot(r3_left, r3_right)
    r3_value = r3_value.to(tl.float32)
    tl.store($(vmm_ptr) + ((r3_row[:, None] * $(cols)) + r3_col[None, :]), r3_value)
    z = tl.arange($(2*half*cols))
    value = tl.load($(vmm_ptr) + ((((z / $(cols)) % $(2*half)) * $(cols)) + (z % $(cols))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(2*half*cols)])
    tl.store($(out_ptr) + z, value)
  }

def original1 (half cols width : Nat) (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.load($(input0_ptr) + ((((((((r1_z / $(width)) % $(2*half)) * $(width)) + (r1_z % $(width))) / $(half*width)) % $(2)) * $(half*width)) + ((((r1_z / $(width)) % $(2*half)) % $(half)) * $(width)) + (r1_z % $(width))), dtype=tl.bfloat16)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vto_copy_ptr) + r1_z, r1_value)
  }

def original1Execution {α : Type} [Inhabited α] (M : Algebra α) (half cols width : Nat) (n : Nat) (initial : State α) :
    {final : State α // run (model M) (original1 half cols width n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,supported,supported_real]
  rfl
#axiomsClean original1Execution

theorem original_stages (half cols width : Nat) : (originalSource half cols width).surfaceBody =
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original0 (2*half) cols width (cols*width)).surfaceBody ++ ((original1 half cols width (2*half*width)).surfaceBody ++ ((VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original2 (2*half) cols width (cols*width)).surfaceBody ++ ((VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original3 (2*half) cols width).surfaceBody ++ ((VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original4 (2*half) cols width (2*half*cols)).surfaceBody)))) := by rfl
#axiomsClean original_stages

def candidateSource (half cols width : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let vmm_ptr : RegionName := "vmm"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r0_z = tl.arange($(cols*width))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(width)) % $(cols)) * $(width)) + (r0_z % $(width))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(cols*width)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
    r1_row = tl.arange($(2*half))
    r1_col = tl.arange($(cols))
    r1_lane = tl.arange($(width))
    r1_left = tl.load($(input0_ptr) + ((((((((((r1_row[:, None] * $(width)) + r1_lane[None, :]) / $(width)) % $(2*half)) * $(width)) + (((r1_row[:, None] * $(width)) + r1_lane[None, :]) % $(width))) / $(half*width)) % $(2)) * $(half*width)) + ((((((r1_row[:, None] * $(width)) + r1_lane[None, :]) / $(width)) % $(2*half)) % $(half)) * $(width)) + (((r1_row[:, None] * $(width)) + r1_lane[None, :]) % $(width))), dtype=tl.bfloat16)
    r1_right = tl.load($(candidate_vmul_ptr) + (((r1_col[None, :] % $(cols)) * $(width)) + (r1_lane[:, None] % $(width))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.float32)
    tl.store($(candidate_vmm_ptr) + ((r1_row[:, None] * $(cols)) + r1_col[None, :]), r1_value)
    z = tl.arange($(2*half*cols))
    value = tl.load($(candidate_vmm_ptr) + ((((z / $(cols)) % $(2*half)) * $(cols)) + (z % $(cols))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(2*half*cols)])
    tl.store($(out_ptr) + z, value)
  }

def candidate1 (half cols width : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r1_row = tl.arange($(2*half))
    r1_col = tl.arange($(cols))
    r1_lane = tl.arange($(width))
    r1_left = tl.load($(input0_ptr) + ((((((((((r1_row[:, None] * $(width)) + r1_lane[None, :]) / $(width)) % $(2*half)) * $(width)) + (((r1_row[:, None] * $(width)) + r1_lane[None, :]) % $(width))) / $(half*width)) % $(2)) * $(half*width)) + ((((((r1_row[:, None] * $(width)) + r1_lane[None, :]) / $(width)) % $(2*half)) % $(half)) * $(width)) + (((r1_row[:, None] * $(width)) + r1_lane[None, :]) % $(width))), dtype=tl.bfloat16)
    r1_right = tl.load($(candidate_vmul_ptr) + (((r1_col[None, :] % $(cols)) * $(width)) + (r1_lane[:, None] % $(width))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.float32)
    tl.store($(candidate_vmm_ptr) + ((r1_row[:, None] * $(cols)) + r1_col[None, :]), r1_value)
  }

def candidate1Execution {α : Type} [Inhabited α] (M : Algebra α) (half cols width : Nat) (initial : State α) :
    {final : State α // run (model M) (candidate1 half cols width).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,supported,supported_real]
  rfl
#axiomsClean candidate1Execution

theorem candidate_stages (half cols width : Nat) : (candidateSource half cols width).surfaceBody =
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.candidate0 (2*half) cols width (cols*width)).surfaceBody ++ ((candidate1 half cols width).surfaceBody ++ ((VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.candidate2 (2*half) cols width (2*half*cols)).surfaceBody)) := by rfl
#axiomsClean candidate_stages

end
end VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original_instance :
    VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.Kernels.original =
      originalSource 128 128 2048 := by rfl
theorem candidate_instance :
    VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.Kernels.candidate =
      candidateSource 128 128 2048 := by rfl

theorem original1_same {α : Type} [Inhabited α] (M : Algebra α)
    (half cols width n : Nat) (hp : 0<half) (wp : 0<width) (initial : State α) :
    (original1Execution M half cols width n initial).val =
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original1Execution
        M (2*half) cols width n initial).val := by
  simp only [original1Execution,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original1Execution,
    VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.Index.original_input_index_normalized,hp,wp]

theorem candidate1_same {α : Type} [Inhabited α] (M : Algebra α)
    (half cols width : Nat) (hp : 0<half) (wp : 0<width) (initial : State α) :
    (candidate1Execution M half cols width initial).val =
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.candidate1Execution
        M (2*half) cols width initial).val := by
  simp only [candidate1Execution,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.candidate1Execution,
    VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.Index.candidate_input_index_normalized,hp,wp]

#axiomsClean original_instance
#axiomsClean candidate_instance
#axiomsClean original1_same
#axiomsClean candidate1_same
end
end VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original1_run_eq {α : Type} [Inhabited α] (M : Algebra α)
    (half cols width n : Nat) (hp : 0<half) (wp : 0<width) (initial : State α) :
    run (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M)
      (original1 half cols width n).surfaceBody initial =
    run (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M)
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original1
        (2*half) cols width n).surfaceBody initial := by
  rw [(original1Execution M half cols width n initial).property,
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original1Execution
      M (2*half) cols width n initial).property,original1_same M half cols width n hp wp initial]

theorem candidate1_run_eq {α : Type} [Inhabited α] (M : Algebra α)
    (half cols width : Nat) (hp : 0<half) (wp : 0<width) (initial : State α) :
    run (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M)
      (candidate1 half cols width).surfaceBody initial =
    run (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M)
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.candidate1
        (2*half) cols width).surfaceBody initial := by
  rw [(candidate1Execution M half cols width initial).property,
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.candidate1Execution
      M (2*half) cols width initial).property,candidate1_same M half cols width hp wp initial]

theorem original1_safe {α : Type} [Inhabited α] (M : Algebra α) (half cols width : Nat)
    (hp : 0<half) (pc : 0<cols) (wp : 0<width) (n : Nat)
    (bounds : RegionName → Nat) (hr : (2*half)*width≤bounds "input0")
    (hw : n≤bounds "vto_copy") (initial : State α) :
    Safety.traceSafeList
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M)
      bounds (original1 half cols width n).surfaceBody initial := by
  have old := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original1_safe
    M (2*half) cols width (by omega) pc wp n bounds hr hw initial
  simpa [original1,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original1,
    ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,
    VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.Index.original_input_index_normalized,hp,wp] using old

theorem candidate1_safe {α : Type} [Inhabited α] (M : Algebra α) (half cols width : Nat)
    (hp : 0<half) (pc : 0<cols) (wp : 0<width)
    (bounds : RegionName → Nat) (hl : (2*half)*width≤bounds "input0")
    (hr : cols*width≤bounds "candidate_vmul") (hw : (2*half)*cols≤bounds "candidate_vmm")
    (initial : State α) :
    Safety.traceSafeList
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M)
      bounds (candidate1 half cols width).surfaceBody initial := by
  have old := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.candidate1_safe
    M (2*half) cols width (by omega) pc wp bounds hl hr hw initial
  simpa [candidate1,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.candidate1,
    ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,
    VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.Index.candidate_input_index_normalized,hp,wp] using old

#axiomsClean original1_run_eq
#axiomsClean candidate1_run_eq
#axiomsClean original1_safe
#axiomsClean candidate1_safe
end
end VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original_trace_run {α : Type} [Inhabited α] (M : Algebra α) (half cols width : Nat)
    (hp : 0<half) (wp : 0<width) (initial : State α)
    (t : VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.OriginalTrace M (2*half) cols width initial) :
    run (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M) (originalSource half cols width).surfaceBody initial = some t.s4 := by
  rw [original_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,original1_run_eq M half cols width (2*half*width) hp wp t.s0,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  rw [run_append,t.h3]
  simp only [Option.bind_some]
  exact t.h4

theorem original_trace_safe {α : Type} [Inhabited α] (M : Algebra α) (half cols width : Nat)
    (hp : 0<half) (pc : 0<cols) (wp : 0<width) (bounds : RegionName → Nat)
    (h0 : cols*width≤bounds "parameter0")
    (h1 : 2*half*width≤bounds "input0")
    (h2 : cols*width≤bounds "vmul")
    (h3 : 2*half*width≤bounds "vto_copy")
    (h4 : cols*width≤bounds "vto_copy_1")
    (h5 : 2*half*cols≤bounds "vmm")
    (h6 : 2*half*cols≤bounds "out")
    (initial : State α) (t : VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.OriginalTrace M (2*half) cols width initial) :
    Safety.traceSafeList (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M) bounds (originalSource half cols width).surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original0_safe M (2*half) cols width (by omega) pc wp (cols*width) bounds h0 h2 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe M half cols width hp pc wp (2*half*width) bounds h1 h3 t.s0,?_⟩
  intro z1 hz1
  rw [original1_run_eq M half cols width (2*half*width) hp wp t.s0] at hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original2_safe M (2*half) cols width (by omega) pc wp (cols*width) bounds h2 h4 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original3_safe M (2*half) cols width (by omega) pc wp bounds h3 h4 h5 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  exact VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.original4_safe M (2*half) cols width (by omega) pc wp (2*half*cols) bounds h5 h6 t.s3

#axiomsClean original_trace_run
#axiomsClean original_trace_safe

theorem candidate_trace_run {α : Type} [Inhabited α] (M : Algebra α) (half cols width : Nat)
    (hp : 0<half) (wp : 0<width) (initial : State α)
    (t : VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.CandidateTrace M (2*half) cols width initial) :
    run (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M) (candidateSource half cols width).surfaceBody initial = some t.s2 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,candidate1_run_eq M half cols width hp wp t.s0,t.h1]
  simp only [Option.bind_some]
  exact t.h2

theorem candidate_trace_safe {α : Type} [Inhabited α] (M : Algebra α) (half cols width : Nat)
    (hp : 0<half) (pc : 0<cols) (wp : 0<width) (bounds : RegionName → Nat)
    (h0 : cols*width≤bounds "parameter0")
    (h1 : 2*half*width≤bounds "input0")
    (h2 : cols*width≤bounds "candidate_vmul")
    (h3 : 2*half*cols≤bounds "candidate_vmm")
    (h4 : 2*half*cols≤bounds "out")
    (initial : State α) (t : VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.CandidateTrace M (2*half) cols width initial) :
    Safety.traceSafeList (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model M) bounds (candidateSource half cols width).surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.candidate0_safe M (2*half) cols width (by omega) pc wp (cols*width) bounds h0 h2 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe M half cols width hp pc wp bounds h1 h2 h3 t.s0,?_⟩
  intro z1 hz1
  rw [candidate1_run_eq M half cols width hp wp t.s0] at hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  exact VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.candidate2_safe M (2*half) cols width (by omega) pc wp (2*half*cols) bounds h3 h4 t.s1

#axiomsClean candidate_trace_run
#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph
noncomputable section
open scoped VeriTile.Spec
abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.IO.FP.admissible α
def source (candidate : Bool) : ComputeKernel :=
  if candidate then VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.candidateSource 128 128 2048 else VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.originalSource 128 128 2048

def pipeline {α : Type} (M : Algebra α) (candidate : Bool)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (io α) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model M,pids := fun _ => 0}]
  outputPrecision := [.fp32]

/-- Full safe successful typed IO equivalence with the canonical task IO.
The selected dot model widens each BF16 operand before the same ordered FP32
scalar reduction. No input restriction or numerical rewrite assumption is added. -/
theorem equivalent {α : Type} [Inhabited α] (M : Algebra α)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline M Bool.false allowed domain ≡[R] pipeline M Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds boundedIO initial _
  change (io α).InBounds bounds vals at boundedIO
  have hparameter0 : 262144≤bounds "parameter0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "parameter0" :=
      boundedIO.2.1 (0 : Fin 2) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hinput0 : 524288≤bounds "input0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "input0" :=
      boundedIO.2.1 (1 : Fin 2) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hout : 32768≤bounds "out" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "out" :=
      boundedIO.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmul : 262144≤bounds "vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vmul" :=
      boundedIO.2.2.2 (0 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvto_copy : 524288≤bounds "vto_copy" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vto_copy" :=
      boundedIO.2.2.2 (1 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvto_copy_1 : 262144≤bounds "vto_copy_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "vto_copy_1" :=
      boundedIO.2.2.2 (2 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmm : 32768≤bounds "vmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "vmm" :=
      boundedIO.2.2.2 (3 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmul : 262144≤bounds "candidate_vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [262144] (i,PUnit.unit) < bounds "candidate_vmul" :=
      boundedIO.2.2.2 (4 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmm : 32768≤bounds "candidate_vmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [32768] (i,PUnit.unit) < bounds "candidate_vmm" :=
      boundedIO.2.2.2 (5 : Fin 6) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  let job : Invocation α := {kernel := source Bool.false,backend := model M,pids := fun _ => 0}
  let seed := job.initial initial
  obtain ⟨left⟩ : Nonempty (OriginalTrace M 256 128 2048 seed) := ⟨originalTrace M 256 128 2048 seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace M 256 128 2048 seed) := ⟨candidateTrace M 256 128 2048 seed⟩
  refine ⟨?_,?_,left.s4,right.s2,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.original_trace_safe M 128 128 2048 (by decide) (by decide) (by decide) bounds hparameter0 hinput0 hvmul hvto_copy hvto_copy_1 hvmm hout seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.candidate_trace_safe M 128 128 2048 (by decide) (by decide) (by decide) bounds hparameter0 hinput0 hcandidate_vmul hcandidate_vmm hout seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.original_trace_run M 128 128 2048 (by decide) (by decide) seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph.candidate_trace_run M 128 128 2048 (by decide) (by decide) seed right
  · intro o j _
    have only : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s4.mem "out" (TileShape.linearIndex [32768] j)) =
      mapCell id (right.s2.mem "out" (TileShape.linearIndex [32768] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (trace_same_output M 256 128 2048 seed left right j.1)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have ovmul := outside_of_lanes (n := 262144) q "vmul" offset fun i => by
      have h : q≠"vmul" ∨ offset≠TileShape.linearIndex [262144] (i,PUnit.unit) :=
        outside.2 (0 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy := outside_of_lanes (n := 524288) q "vto_copy" offset fun i => by
      have h : q≠"vto_copy" ∨ offset≠TileShape.linearIndex [524288] (i,PUnit.unit) :=
        outside.2 (1 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_1 := outside_of_lanes (n := 262144) q "vto_copy_1" offset fun i => by
      have h : q≠"vto_copy_1" ∨ offset≠TileShape.linearIndex [262144] (i,PUnit.unit) :=
        outside.2 (2 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovmm := outside_of_lanes (n := 32768) q "vmm" offset fun i => by
      have h : q≠"vmm" ∨ offset≠TileShape.linearIndex [32768] (i,PUnit.unit) :=
        outside.2 (3 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 32768) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [32768] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      original_trace_frame M 256 128 2048 seed left q offset ovmul ovto_copy ovto_copy_1 ovmm oout
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have ocandidate_vmul := outside_of_lanes (n := 262144) q "candidate_vmul" offset fun i => by
      have h : q≠"candidate_vmul" ∨ offset≠TileShape.linearIndex [262144] (i,PUnit.unit) :=
        outside.2 (4 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vmm := outside_of_lanes (n := 32768) q "candidate_vmm" offset fun i => by
      have h : q≠"candidate_vmm" ∨ offset≠TileShape.linearIndex [32768] (i,PUnit.unit) :=
        outside.2 (5 : Fin 6) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 32768) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [32768] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      candidate_trace_frame M 256 128 2048 seed right q offset ocandidate_vmul ocandidate_vmm oout

#axiomsClean equivalent
end
end VeriTile.Bench.PretrainKernels.local_router_gating_batch_invariant.SourceGraph