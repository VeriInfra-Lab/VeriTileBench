import bench.pretrain_kernels.tasks.local_triton_router_cast.Proofs.FP.Graph
import VeriTile.Triton.Float.ExecutionProfile
import VeriTile.Triton.Float.ScalarBackend
import VeriTile.Triton.Float.ScalarOpsLaws
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_deepgemm_grouped_accum_wgrad.IO

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Carrier := FP.Value .fp32

/-- FP32 arithmetic is strict software arithmetic. The source's BF16 casts
and unused parameter arithmetic remain supplied by rest; the ordered-dot
adapter gives both source spellings the same operand widening. -/
def base (rest : Algebra Carrier) : Algebra Carrier :=
  (FP.Software.scalarFP32 rest).withDefaultPrecision .fp32

def model (rest : Algebra Carrier) : Algebra Carrier :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model (base rest)

def widen (rest : Algebra Carrier) (x : Carrier) : Carrier :=
  (base rest).cast (some .fp32) .bf16 .fp32 x

theorem model_add (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary none .real .add a b = FP.add .ieeeValue a b := rfl
theorem model_add_explicit (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary (some .fp32) .real .add a b = FP.add .ieeeValue a b := rfl
theorem add_commute (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary none .real .add a b = (model rest).binary none .real .add b a :=
  FP.ScalarOpsLaws.add_comm .ieeeValue a b
theorem model_load (rest : Algebra Carrier) (a : Carrier) : (model rest).fp32Load a=a := rfl
theorem cast_same (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) (a : Carrier) :
    (model rest).cast p d d a=a :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.cast_same (base rest) p d a
theorem cast_real (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .fp32 .real a=a := by
  simp [model,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar]
theorem cast_widen (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .bf16 .real a=widen rest a :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.cast_widen (base rest) p a
theorem literal_zero (rest : Algebra Carrier) :
    (model rest).literal none .real 0=FP.Value.zero .fp32 := by
  simp [model,base,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    Algebra.withDefaultPrecision,resolvePrecision,FP.Software.scalarFP32,FP.Software.fp32Context]
theorem literal_zero_explicit (rest : Algebra Carrier) :
    (model rest).literal (some .fp32) .real 0=FP.Value.zero .fp32 := by
  simpa [model,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    base,Algebra.withDefaultPrecision,resolvePrecision] using literal_zero rest

theorem dot_real (rest : Algebra Carrier) (p : Option ComputeDType) {m k n : Nat}
    (a : Values Carrier .real [m,k]) (b : Values Carrier .real [k,n]) :
    (model rest).dot p (batch := []) a b =
      some (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
        .fp32 .fp32 [] a b) :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.supported_real
    (base rest) p (batch := []) (m := m) (k := k) (n := n) a b
theorem dot_supported (rest : Algebra Carrier) (p : Option ComputeDType) {m k n : Nat}
    (a : Values Carrier .bf16 [m,k]) (b : Values Carrier .bf16 [k,n]) :
    (model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) a b =
      some (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
        .bf16 .bf16 [] a b) :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.supported
    (base rest) p .bf16 .bf16 (Or.inl ⟨rfl,rfl⟩) (batch := []) (m := m) (k := k) (n := n) a b

#axiomsClean model_add
#axiomsClean model_add_explicit
#axiomsClean add_commute
#axiomsClean model_load
#axiomsClean cast_same
#axiomsClean cast_real
#axiomsClean cast_widen
#axiomsClean literal_zero
#axiomsClean literal_zero_explicit
#axiomsClean dot_real
#axiomsClean dot_supported
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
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
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmm_2_ptr : RegionName := "vmm_2"
  let vselect_backward_ptr : RegionName := "vselect_backward"
  let vmm_3_ptr : RegionName := "vmm_3"
  let vselect_backward_1_ptr : RegionName := "vselect_backward_1"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r0_z = tl.arange($(524288))
    r0_value = tl.load($(input0_ptr) + ((((r0_z / $(2048)) % $(256)) * $(2048)) + (r0_z % $(2048))), dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(524288)])
    tl.store($(vto_copy_2_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(163840))
    r1_value = tl.load($(input1_ptr) + ((((r1_z / $(640)) % $(256)) * $(640)) + (r1_z % $(640))), dtype=tl.bfloat16)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(163840)])
    tl.store($(vto_copy_3_ptr) + r1_z, r1_value)
    r2_row = tl.arange($(640))
    r2_col = tl.arange($(2048))
    r2_lane = tl.arange($(128))
    r2_left = tl.load($(vto_copy_3_ptr) + ((((r2_lane[None, :] + $(128)) % $(256)) * $(640)) + (r2_row[:, None] % $(640))), dtype=tl.float32)
    r2_right = tl.load($(vto_copy_2_ptr) + ((((r2_lane[:, None] + $(128)) % $(256)) * $(2048)) + (r2_col[None, :] % $(2048))), dtype=tl.float32)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.float32)
    tl.store($(vmm_2_ptr) + ((r2_row[:, None] * $(2048)) + r2_col[None, :]), r2_value)
    r3_z = tl.arange($(2621440))
    r3_value = tl.where((((r3_z / $(1310720)) % $(2)) == $(1)), tl.load($(vmm_2_ptr) + ((((r3_z / $(2048)) % $(640)) * $(2048)) + (r3_z % $(2048))), dtype=tl.float32), 0.0)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(2621440)])
    tl.store($(vselect_backward_ptr) + r3_z, r3_value)
    r4_row = tl.arange($(640))
    r4_col = tl.arange($(2048))
    r4_lane = tl.arange($(128))
    r4_left = tl.load($(vto_copy_3_ptr) + (((r4_lane[None, :] % $(256)) * $(640)) + (r4_row[:, None] % $(640))), dtype=tl.float32)
    r4_right = tl.load($(vto_copy_2_ptr) + (((r4_lane[:, None] % $(256)) * $(2048)) + (r4_col[None, :] % $(2048))), dtype=tl.float32)
    r4_value = tl.dot(r4_left, r4_right)
    r4_value = r4_value.to(tl.float32)
    tl.store($(vmm_3_ptr) + ((r4_row[:, None] * $(2048)) + r4_col[None, :]), r4_value)
    r5_z = tl.arange($(2621440))
    r5_value = tl.where((((r5_z / $(1310720)) % $(2)) == $(0)), tl.load($(vmm_3_ptr) + ((((r5_z / $(2048)) % $(640)) * $(2048)) + (r5_z % $(2048))), dtype=tl.float32), 0.0)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(2621440)])
    tl.store($(vselect_backward_1_ptr) + r5_z, r5_value)
    r6_z = tl.arange($(2621440))
    r6_value = (tl.load($(vselect_backward_ptr) + ((((r6_z / $(1310720)) % $(2)) * $(1310720)) + (((r6_z / $(2048)) % $(640)) * $(2048)) + (r6_z % $(2048))), dtype=tl.float32) + tl.load($(vselect_backward_1_ptr) + ((((r6_z / $(1310720)) % $(2)) * $(1310720)) + (((r6_z / $(2048)) % $(640)) * $(2048)) + (r6_z % $(2048))), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(2621440)])
    tl.store($(vadd_ptr) + r6_z, r6_value)
    z = tl.arange($(2621440))
    value = tl.load($(vadd_ptr) + ((((z / $(1310720)) % $(2)) * $(1310720)) + (((z / $(2048)) % $(640)) * $(2048)) + (z % $(2048))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(2621440)])
    tl.store($(out_ptr) + z, value)
  }

def original0 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.load($(input0_ptr) + ((((r0_z / $(2048)) % $(256)) * $(2048)) + (r0_z % $(2048))), dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vto_copy_2_ptr) + r0_z, r0_value)
  }

def original0Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original0 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original0Execution

def original1 (n : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.load($(input1_ptr) + ((((r1_z / $(640)) % $(256)) * $(640)) + (r1_z % $(640))), dtype=tl.bfloat16)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vto_copy_3_ptr) + r1_z, r1_value)
  }

def original1Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original1 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original1Execution

def original2 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmm_2_ptr : RegionName := "vmm_2"
  triton {
    r2_row = tl.arange($(rows))
    r2_col = tl.arange($(cols))
    r2_lane = tl.arange($(128))
    r2_left = tl.load($(vto_copy_3_ptr) + ((((r2_lane[None, :] + $(128)) % $(256)) * $(640)) + (r2_row[:, None] % $(640))), dtype=tl.float32)
    r2_right = tl.load($(vto_copy_2_ptr) + ((((r2_lane[:, None] + $(128)) % $(256)) * $(2048)) + (r2_col[None, :] % $(2048))), dtype=tl.float32)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.float32)
    tl.store($(vmm_2_ptr) + ((r2_row[:, None] * $(cols)) + r2_col[None, :]), r2_value)
  }

def original2Execution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original2 rows cols).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original2Execution

def original3 (n : Nat) : ComputeKernel :=
  let vmm_2_ptr : RegionName := "vmm_2"
  let vselect_backward_ptr : RegionName := "vselect_backward"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.where((((r3_z / $(1310720)) % $(2)) == $(1)), tl.load($(vmm_2_ptr) + ((((r3_z / $(2048)) % $(640)) * $(2048)) + (r3_z % $(2048))), dtype=tl.float32), 0.0)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vselect_backward_ptr) + r3_z, r3_value)
  }

def original3Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original3 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original3Execution

def original4 (rows cols : Nat) : ComputeKernel :=
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmm_3_ptr : RegionName := "vmm_3"
  triton {
    r4_row = tl.arange($(rows))
    r4_col = tl.arange($(cols))
    r4_lane = tl.arange($(128))
    r4_left = tl.load($(vto_copy_3_ptr) + (((r4_lane[None, :] % $(256)) * $(640)) + (r4_row[:, None] % $(640))), dtype=tl.float32)
    r4_right = tl.load($(vto_copy_2_ptr) + (((r4_lane[:, None] % $(256)) * $(2048)) + (r4_col[None, :] % $(2048))), dtype=tl.float32)
    r4_value = tl.dot(r4_left, r4_right)
    r4_value = r4_value.to(tl.float32)
    tl.store($(vmm_3_ptr) + ((r4_row[:, None] * $(cols)) + r4_col[None, :]), r4_value)
  }

def original4Execution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original4 rows cols).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original4Execution

def original5 (n : Nat) : ComputeKernel :=
  let vmm_3_ptr : RegionName := "vmm_3"
  let vselect_backward_1_ptr : RegionName := "vselect_backward_1"
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.where((((r5_z / $(1310720)) % $(2)) == $(0)), tl.load($(vmm_3_ptr) + ((((r5_z / $(2048)) % $(640)) * $(2048)) + (r5_z % $(2048))), dtype=tl.float32), 0.0)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vselect_backward_1_ptr) + r5_z, r5_value)
  }

def original5Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original5 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original5Execution

def original6 (n : Nat) : ComputeKernel :=
  let vselect_backward_ptr : RegionName := "vselect_backward"
  let vselect_backward_1_ptr : RegionName := "vselect_backward_1"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r6_z = tl.arange($(n))
    r6_value = (tl.load($(vselect_backward_ptr) + ((((r6_z / $(1310720)) % $(2)) * $(1310720)) + (((r6_z / $(2048)) % $(640)) * $(2048)) + (r6_z % $(2048))), dtype=tl.float32) + tl.load($(vselect_backward_1_ptr) + ((((r6_z / $(1310720)) % $(2)) * $(1310720)) + (((r6_z / $(2048)) % $(640)) * $(2048)) + (r6_z % $(2048))), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(vadd_ptr) + r6_z, r6_value)
  }

def original6Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original6 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original6Execution

def original7 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vadd_ptr : RegionName := "vadd"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vadd_ptr) + ((((z / $(1310720)) % $(2)) * $(1310720)) + (((z / $(2048)) % $(640)) * $(2048)) + (z % $(2048))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def original7Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original7 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original7Execution

theorem original_stages : originalSource.surfaceBody =
    (original0 524288).surfaceBody ++ ((original1 163840).surfaceBody ++ ((original2 640 2048).surfaceBody ++ ((original3 2621440).surfaceBody ++ ((original4 640 2048).surfaceBody ++ ((original5 2621440).surfaceBody ++ ((original6 2621440).surfaceBody ++ ((original7 2621440).surfaceBody))))))) := by rfl
#axiomsClean original_stages

def candidateSource : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let parameter0_ptr : RegionName := "parameter0"
  let out_ptr : RegionName := "out"
  let vmm_2_ptr : RegionName := "vmm_2"
  let vmm_3_ptr : RegionName := "vmm_3"
  let vadd_ptr : RegionName := "vadd"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  let candidate_vstack_ptr : RegionName := "candidate_vstack"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r0_z = tl.arange($(2621440))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(1310720)) % $(2)) * $(1310720)) + (((r0_z / $(2048)) % $(640)) * $(2048)) + (r0_z % $(2048))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(2621440)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
    r1_row = tl.arange($(640))
    r1_col = tl.arange($(2048))
    r1_lane = tl.arange($(128))
    r1_left = tl.load($(input1_ptr) + ((((((r1_lane[None, :] * $(640)) + r1_row[:, None]) / $(640)) % $(256)) * $(640)) + (((r1_lane[None, :] * $(640)) + r1_row[:, None]) % $(640))), dtype=tl.bfloat16)
    r1_right = tl.load($(input0_ptr) + (((r1_lane[:, None] % $(256)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.float32)
    tl.store($(candidate_vmm_2_ptr) + ((r1_row[:, None] * $(2048)) + r1_col[None, :]), r1_value)
    r2_row = tl.arange($(640))
    r2_col = tl.arange($(2048))
    r2_lane = tl.arange($(128))
    r2_left = tl.load($(input1_ptr) + ((((((r2_lane[None, :] * $(640)) + r2_row[:, None] + $(81920)) / $(640)) % $(256)) * $(640)) + (((r2_lane[None, :] * $(640)) + r2_row[:, None] + $(81920)) % $(640))), dtype=tl.bfloat16)
    r2_right = tl.load($(input0_ptr) + ((((r2_lane[:, None] + $(128)) % $(256)) * $(2048)) + (r2_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.float32)
    tl.store($(candidate_vmm_3_ptr) + ((r2_row[:, None] * $(2048)) + r2_col[None, :]), r2_value)
    r3_z = tl.arange($(2621440))
    r3_value = tl.where(((r3_z / $(1310720)) % $(2)) < $(1), tl.load($(candidate_vmm_2_ptr) + ((((r3_z / $(2048)) % $(640)) * $(2048)) + (r3_z % $(2048))), dtype=tl.float32), tl.load($(candidate_vmm_3_ptr) + ((((r3_z / $(2048)) % $(640)) * $(2048)) + (r3_z % $(2048))), dtype=tl.float32))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(2621440)])
    tl.store($(candidate_vstack_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(2621440))
    r4_value = (0.0 + tl.load($(candidate_vstack_ptr) + ((((r4_z / $(1310720)) % $(2)) * $(1310720)) + (((r4_z / $(2048)) % $(640)) * $(2048)) + (r4_z % $(2048))), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(2621440)])
    tl.store($(candidate_vadd_ptr) + r4_z, r4_value)
    z = tl.arange($(2621440))
    value = tl.load($(candidate_vadd_ptr) + ((((z / $(1310720)) % $(2)) * $(1310720)) + (((z / $(2048)) % $(640)) * $(2048)) + (z % $(2048))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(2621440)])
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
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean candidate0Execution

def candidate1 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  triton {
    r1_row = tl.arange($(rows))
    r1_col = tl.arange($(cols))
    r1_lane = tl.arange($(128))
    r1_left = tl.load($(input1_ptr) + ((((((r1_lane[None, :] * $(640)) + r1_row[:, None]) / $(640)) % $(256)) * $(640)) + (((r1_lane[None, :] * $(640)) + r1_row[:, None]) % $(640))), dtype=tl.bfloat16)
    r1_right = tl.load($(input0_ptr) + (((r1_lane[:, None] % $(256)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.float32)
    tl.store($(candidate_vmm_2_ptr) + ((r1_row[:, None] * $(cols)) + r1_col[None, :]), r1_value)
  }

def candidate1Execution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate1 rows cols).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean candidate1Execution

def candidate2 (rows cols shift : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  triton {
    r2_row = tl.arange($(rows))
    r2_col = tl.arange($(cols))
    r2_lane = tl.arange($(128))
    r2_left = tl.load($(input1_ptr) + ((((((r2_lane[None, :] * $(640)) + r2_row[:, None] + $(shift)) / $(640)) % $(256)) * $(640)) + (((r2_lane[None, :] * $(640)) + r2_row[:, None] + $(shift)) % $(640))), dtype=tl.bfloat16)
    r2_right = tl.load($(input0_ptr) + ((((r2_lane[:, None] + $(128)) % $(256)) * $(2048)) + (r2_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.float32)
    tl.store($(candidate_vmm_3_ptr) + ((r2_row[:, None] * $(cols)) + r2_col[None, :]), r2_value)
  }

def candidate2Execution (rest : Algebra Carrier) (rows cols shift : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate2 rows cols shift).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean candidate2Execution

def candidate3 (n : Nat) : ComputeKernel :=
  let candidate_vmm_2_ptr : RegionName := "candidate_vmm_2"
  let candidate_vmm_3_ptr : RegionName := "candidate_vmm_3"
  let candidate_vstack_ptr : RegionName := "candidate_vstack"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.where(((r3_z / $(1310720)) % $(2)) < $(1), tl.load($(candidate_vmm_2_ptr) + ((((r3_z / $(2048)) % $(640)) * $(2048)) + (r3_z % $(2048))), dtype=tl.float32), tl.load($(candidate_vmm_3_ptr) + ((((r3_z / $(2048)) % $(640)) * $(2048)) + (r3_z % $(2048))), dtype=tl.float32))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(candidate_vstack_ptr) + r3_z, r3_value)
  }

def candidate3Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate3 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean candidate3Execution

def candidate4 (n : Nat) : ComputeKernel :=
  let candidate_vstack_ptr : RegionName := "candidate_vstack"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r4_z = tl.arange($(n))
    r4_value = (0.0 + tl.load($(candidate_vstack_ptr) + ((((r4_z / $(1310720)) % $(2)) * $(1310720)) + (((r4_z / $(2048)) % $(640)) * $(2048)) + (r4_z % $(2048))), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(candidate_vadd_ptr) + r4_z, r4_value)
  }

def candidate4Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate4 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean candidate4Execution

def candidate5 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vadd_ptr) + ((((z / $(1310720)) % $(2)) * $(1310720)) + (((z / $(2048)) % $(640)) * $(2048)) + (z % $(2048))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate5Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate5 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean candidate5Execution

theorem candidate_stages : candidateSource.surfaceBody =
    (candidate0 2621440).surfaceBody ++ ((candidate1 640 2048).surfaceBody ++ ((candidate2 640 2048 81920).surfaceBody ++ ((candidate3 2621440).surfaceBody ++ ((candidate4 2621440).surfaceBody ++ ((candidate5 2621440).surfaceBody))))) := by rfl
#axiomsClean candidate_stages

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def localIndex (z : Nat) : Nat := (z/2048%640)*2048+z%2048
def groupIndex (z : Nat) : Nat := z/1310720%2
def fullIndex (z : Nat) : Nat := groupIndex z*1310720+localIndex z

theorem localIndex_bound (z : Nat) : localIndex z<1310720 := by
  have h₀ := Nat.mod_lt (z/2048) (by decide : 0<640)
  have h₁ := Nat.mod_lt z (by decide : 0<2048)
  change (z/2048%640)*2048+z%2048<1310720
  omega
theorem groupIndex_bound (z : Nat) : groupIndex z<2 := by exact Nat.mod_lt _ (by decide)
theorem fullIndex_eq (i : Fin 2621440) : fullIndex i.val=i.val := by
  have h := i.isLt
  dsimp [fullIndex,groupIndex,localIndex]
  omega

theorem copyIndex0 (i : Fin 524288) : (i.val/2048%256)*2048+i.val%2048=i.val := by
  have h := i.isLt
  omega
theorem copyIndex1 (i : Fin 163840) : (i.val/640%256)*640+i.val%640=i.val := by
  have h := i.isLt
  omega

theorem original0_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (original0Execution rest n initial).val.mem "vto_copy_2" i.val = Cell.mk .real (widen rest (Cell.read .bf16 (initial.mem "input0" ((i.val/2048%256)*2048+i.val%2048)))) := by
  simp only [original0Execution]
  rw [dense_at n "vto_copy_2" _ _ i.val i.isLt]
  simp only [localIndex,groupIndex,fullIndex,ofFloat,toFloat,cast_same,cast_widen,model_load,id_eq,
    model_add,model_add_explicit,literal_zero,literal_zero_explicit,
    numeric,bop,numericEq,numericLt,natLt,natLe,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv,Nat.add_assoc]
  try simp only [show (0.0 : ℝ)=0 by norm_num,literal_zero,literal_zero_explicit]
  try rfl
#axiomsClean original0_at

theorem original1_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (original1Execution rest n initial).val.mem "vto_copy_3" i.val = Cell.mk .real (widen rest (Cell.read .bf16 (initial.mem "input1" ((i.val/640%256)*640+i.val%640)))) := by
  simp only [original1Execution]
  rw [dense_at n "vto_copy_3" _ _ i.val i.isLt]
  simp only [localIndex,groupIndex,fullIndex,ofFloat,toFloat,cast_same,cast_widen,model_load,id_eq,
    model_add,model_add_explicit,literal_zero,literal_zero_explicit,
    numeric,bop,numericEq,numericLt,natLt,natLe,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv,Nat.add_assoc]
  try simp only [show (0.0 : ℝ)=0 by norm_num,literal_zero,literal_zero_explicit]
  try rfl
#axiomsClean original1_at

theorem original3_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (original3Execution rest n initial).val.mem "vselect_backward" i.val = Cell.mk .real (if groupIndex i.val=1 then (Cell.read .real (initial.mem "vmm_2" (localIndex i.val))) else FP.Value.zero .fp32) := by
  simp only [original3Execution]
  rw [dense_at n "vselect_backward" _ _ i.val i.isLt]
  simp only [localIndex,groupIndex,fullIndex,ofFloat,toFloat,cast_same,cast_widen,model_load,id_eq,
    model_add,model_add_explicit,literal_zero,literal_zero_explicit,
    numeric,bop,numericEq,numericLt,natLt,natLe,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv,Nat.add_assoc]
  try simp only [show (0.0 : ℝ)=0 by norm_num,literal_zero,literal_zero_explicit]
  try rfl
#axiomsClean original3_at

theorem original5_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (original5Execution rest n initial).val.mem "vselect_backward_1" i.val = Cell.mk .real (if groupIndex i.val=0 then (Cell.read .real (initial.mem "vmm_3" (localIndex i.val))) else FP.Value.zero .fp32) := by
  simp only [original5Execution]
  rw [dense_at n "vselect_backward_1" _ _ i.val i.isLt]
  simp only [localIndex,groupIndex,fullIndex,ofFloat,toFloat,cast_same,cast_widen,model_load,id_eq,
    model_add,model_add_explicit,literal_zero,literal_zero_explicit,
    numeric,bop,numericEq,numericLt,natLt,natLe,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv,Nat.add_assoc]
  try simp only [show (0.0 : ℝ)=0 by norm_num,literal_zero,literal_zero_explicit]
  try rfl
#axiomsClean original5_at

theorem original6_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (original6Execution rest n initial).val.mem "vadd" i.val = Cell.mk .real (FP.add .ieeeValue (Cell.read .real (initial.mem "vselect_backward" (fullIndex i.val))) (Cell.read .real (initial.mem "vselect_backward_1" (fullIndex i.val)))) := by
  simp only [original6Execution]
  rw [dense_at n "vadd" _ _ i.val i.isLt]
  simp only [localIndex,groupIndex,fullIndex,ofFloat,toFloat,cast_same,cast_widen,model_load,id_eq,
    model_add,model_add_explicit,literal_zero,literal_zero_explicit,
    numeric,bop,numericEq,numericLt,natLt,natLe,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv,Nat.add_assoc]
  try simp only [show (0.0 : ℝ)=0 by norm_num,literal_zero,literal_zero_explicit]
  try rfl
#axiomsClean original6_at

theorem original7_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (original7Execution rest n initial).val.mem "out" i.val = Cell.mk .real ((Cell.read .real (initial.mem "vadd" (fullIndex i.val)))) := by
  simp only [original7Execution]
  rw [dense_at n "out" _ _ i.val i.isLt]
  simp only [localIndex,groupIndex,fullIndex,ofFloat,toFloat,cast_same,cast_widen,model_load,id_eq,
    model_add,model_add_explicit,literal_zero,literal_zero_explicit,
    numeric,bop,numericEq,numericLt,natLt,natLe,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv,Nat.add_assoc]
  try simp only [show (0.0 : ℝ)=0 by norm_num,literal_zero,literal_zero_explicit]
  try rfl
#axiomsClean original7_at

theorem candidate3_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (candidate3Execution rest n initial).val.mem "candidate_vstack" i.val = Cell.mk .real (if groupIndex i.val=0 then (Cell.read .real (initial.mem "candidate_vmm_2" (localIndex i.val))) else (Cell.read .real (initial.mem "candidate_vmm_3" (localIndex i.val)))) := by
  simp only [candidate3Execution]
  rw [dense_at n "candidate_vstack" _ _ i.val i.isLt]
  simp only [localIndex,groupIndex,fullIndex,ofFloat,toFloat,cast_same,cast_widen,model_load,id_eq,
    model_add,model_add_explicit,literal_zero,literal_zero_explicit,
    numeric,bop,numericEq,numericLt,natLt,natLe,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv,Nat.add_assoc]
  try simp only [show (0.0 : ℝ)=0 by norm_num,literal_zero,literal_zero_explicit]
  try rfl
#axiomsClean candidate3_at

theorem candidate4_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (candidate4Execution rest n initial).val.mem "candidate_vadd" i.val = Cell.mk .real (FP.add .ieeeValue (FP.Value.zero .fp32) (Cell.read .real (initial.mem "candidate_vstack" (fullIndex i.val)))) := by
  simp only [candidate4Execution]
  rw [dense_at n "candidate_vadd" _ _ i.val i.isLt]
  simp only [localIndex,groupIndex,fullIndex,ofFloat,toFloat,cast_same,cast_widen,model_load,id_eq,
    model_add,model_add_explicit,literal_zero,literal_zero_explicit,
    numeric,bop,numericEq,numericLt,natLt,natLe,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv,Nat.add_assoc]
  try simp only [show (0.0 : ℝ)=0 by norm_num,literal_zero,literal_zero_explicit]
  try rfl
#axiomsClean candidate4_at

theorem candidate5_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (candidate5Execution rest n initial).val.mem "out" i.val = Cell.mk .real ((Cell.read .real (initial.mem "candidate_vadd" (fullIndex i.val)))) := by
  simp only [candidate5Execution]
  rw [dense_at n "out" _ _ i.val i.isLt]
  simp only [localIndex,groupIndex,fullIndex,ofFloat,toFloat,cast_same,cast_widen,model_load,id_eq,
    model_add,model_add_explicit,literal_zero,literal_zero_explicit,
    numeric,bop,numericEq,numericLt,natLt,natLe,Broadcast.leftIndex,Broadcast.rightIndex,
    integralMod,integralFloorDiv,Nat.add_assoc]
  try simp only [show (0.0 : ℝ)=0 by norm_num,literal_zero,literal_zero_explicit]
  try rfl
#axiomsClean candidate5_at

#axiomsClean localIndex_bound
#axiomsClean groupIndex_bound
#axiomsClean fullIndex_eq
#axiomsClean copyIndex0
#axiomsClean copyIndex1
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def copiedLeft (s : State Carrier) (g rows : Nat) : Values Carrier .fp32 [rows,128] :=
  fun i => Cell.read .real (s.mem "vto_copy_3" (((i.2.1.val+128*g)%256)*640+i.1.val%640))
def copiedRight (s : State Carrier) (g cols : Nat) : Values Carrier .fp32 [128,cols] :=
  fun i => Cell.read .real (s.mem "vto_copy_2" (((i.1.val+128*g)%256)*2048+i.2.1.val%2048))
def rawLeft (s : State Carrier) (shift rows : Nat) : Values Carrier .bf16 [rows,128] :=
  fun i => Cell.read .bf16 (s.mem "input1"
    (((i.2.1.val*640+i.1.val+shift)/640%256)*640+(i.2.1.val*640+i.1.val+shift)%640))
def rawRight (s : State Carrier) (g cols : Nat) : Values Carrier .bf16 [128,cols] :=
  fun i => Cell.read .bf16 (s.mem "input0" (((i.1.val+128*g)%256)*2048+i.2.1.val%2048))

theorem original2_at (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) (i : Fin (rows*cols)) :
    (original2Execution rest rows cols initial).val.mem "vmm_2" i.val = Cell.mk .real
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
        .fp32 .fp32 [] (copiedLeft initial 1 rows) (copiedRight initial 1 cols)
        (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) := by
  simp only [original2Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "vmm_2" _ _ i.val i.isLt]
  simp only [copiedLeft,copiedRight,ofFloat,toFloat,model_load,cast_same,id_eq,Nat.mul_one]
  apply congrArg (Cell.mk .real)
  apply congrFun
  apply congrArg₂
  · funext j
    simp only [copiedLeft,copiedRight,rawLeft,rawRight,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mul_add_mod_self_right]
  · funext j
    simp only [copiedLeft,copiedRight,rawLeft,rawRight,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mul_add_mod_self_right]

theorem original4_at (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) (i : Fin (rows*cols)) :
    (original4Execution rest rows cols initial).val.mem "vmm_3" i.val = Cell.mk .real
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
        .fp32 .fp32 [] (copiedLeft initial 0 rows) (copiedRight initial 0 cols)
        (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) := by
  simp only [original4Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "vmm_3" _ _ i.val i.isLt]
  simp only [copiedLeft,copiedRight,ofFloat,toFloat,model_load,cast_same,id_eq,Nat.mul_zero,Nat.add_zero]
  apply congrArg (Cell.mk .real)
  apply congrFun
  apply congrArg₂
  · funext j
    simp only [copiedLeft,copiedRight,rawLeft,rawRight,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mul_add_mod_self_right]
  · funext j
    simp only [copiedLeft,copiedRight,rawLeft,rawRight,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mul_add_mod_self_right]

theorem candidate1_at (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) (i : Fin (rows*cols)) :
    (candidate1Execution rest rows cols initial).val.mem "candidate_vmm_2" i.val = Cell.mk .real
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
        .bf16 .bf16 [] (rawLeft initial 0 rows) (rawRight initial 0 cols)
        (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) := by
  simp only [candidate1Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "candidate_vmm_2" _ _ i.val i.isLt]
  simp only [rawLeft,rawRight,ofFloat,toFloat,model_load,cast_same,cast_real,id_eq,Nat.mul_zero,Nat.add_zero]
  apply congrArg (Cell.mk .real)
  apply congrFun
  apply congrArg₂
  · funext j
    simp only [copiedLeft,copiedRight,rawLeft,rawRight,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mul_add_mod_self_right]
  · funext j
    simp only [copiedLeft,copiedRight,rawLeft,rawRight,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mul_add_mod_self_right]

theorem candidate2_at (rest : Algebra Carrier) (rows cols shift : Nat) (initial : State Carrier) (i : Fin (rows*cols)) :
    (candidate2Execution rest rows cols shift initial).val.mem "candidate_vmm_3" i.val = Cell.mk .real
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
        .bf16 .bf16 [] (rawLeft initial shift rows) (rawRight initial 1 cols)
        (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) := by
  simp only [candidate2Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "candidate_vmm_3" _ _ i.val i.isLt]
  simp only [rawLeft,rawRight,ofFloat,toFloat,model_load,cast_same,cast_real,id_eq,Nat.mul_one]
  apply congrArg (Cell.mk .real)
  apply congrFun
  apply congrArg₂
  · funext j
    simp only [copiedLeft,copiedRight,rawLeft,rawRight,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mul_add_mod_self_right]
  · funext j
    simp only [copiedLeft,copiedRight,rawLeft,rawRight,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mul_add_mod_self_right]

theorem flattened_index (row : Fin 640) (lane : Fin 128) (g : Fin 2) :
    ((lane.val*640+row.val+81920*g.val)/640%256)*640+
      (lane.val*640+row.val+81920*g.val)%640 =
    ((lane.val+128*g.val)%256)*640+row.val%640 := by
  have hr := row.isLt
  have hl := lane.isLt
  have hg := g.isLt
  omega

#axiomsClean original2_at
#axiomsClean original4_at
#axiomsClean candidate1_at
#axiomsClean candidate2_at
#axiomsClean flattened_index
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem copied_left_eq (rest : Algebra Carrier) (a b : State Carrier) (g : Fin 2)
    (copies : ∀ i : Fin 163840, Cell.read .real (a.mem "vto_copy_3" i.val) =
      widen rest (Cell.read .bf16 (b.mem "input1" i.val))) :
    copiedLeft a g.val 640 = fun i => widen rest (rawLeft b (81920*g.val) 640 i) := by
  funext i
  have bound : ((i.2.1.val+128*g.val)%256)*640+i.1.val%640 < 163840 := by
    have hr := Nat.mod_lt i.1.val (by decide : 0<640)
    have hl := Nat.mod_lt (i.2.1.val+128*g.val) (by decide : 0<256)
    omega
  have fact := copies ⟨_,bound⟩
  simpa only [copiedLeft,rawLeft,flattened_index] using fact

theorem copied_right_eq (rest : Algebra Carrier) (a b : State Carrier) (g : Fin 2)
    (copies : ∀ i : Fin 524288, Cell.read .real (a.mem "vto_copy_2" i.val) =
      widen rest (Cell.read .bf16 (b.mem "input0" i.val))) :
    copiedRight a g.val 2048 = fun i => widen rest (rawRight b g.val 2048 i) := by
  funext i
  have bound : ((i.1.val+128*g.val)%256)*2048+i.2.1.val%2048 < 524288 := by
    have hc := Nat.mod_lt i.2.1.val (by decide : 0<2048)
    have hl := Nat.mod_lt (i.1.val+128*g.val) (by decide : 0<256)
    omega
  exact copies ⟨_,bound⟩

theorem dot_copies_eq (rest : Algebra Carrier) (a b : State Carrier) (g : Fin 2)
    (copy0 : ∀ i : Fin 524288, Cell.read .real (a.mem "vto_copy_2" i.val) =
      widen rest (Cell.read .bf16 (b.mem "input0" i.val)))
    (copy1 : ∀ i : Fin 163840, Cell.read .real (a.mem "vto_copy_3" i.val) =
      widen rest (Cell.read .bf16 (b.mem "input1" i.val))) :
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
      .fp32 .fp32 [] (copiedLeft a g.val 640) (copiedRight a g.val 2048) =
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
      .bf16 .bf16 [] (rawLeft b (81920*g.val) 640) (rawRight b g.val 2048) := by
  rw [copied_left_eq rest a b g copy1,copied_right_eq rest a b g copy0]
  exact VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values_widen
    (base rest) (rawLeft b (81920*g.val) 640) (rawRight b g.val 2048)

#axiomsClean copied_left_eq
#axiomsClean copied_right_eq
#axiomsClean dot_copies_eq
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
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
  s6 : State Carrier
  s7 : State Carrier
  h0 : run (model rest) (original0 524288).surfaceBody initial = some s0
  h1 : run (model rest) (original1 163840).surfaceBody s0 = some s1
  h2 : run (model rest) (original2 640 2048).surfaceBody s1 = some s2
  h3 : run (model rest) (original3 2621440).surfaceBody s2 = some s3
  h4 : run (model rest) (original4 640 2048).surfaceBody s3 = some s4
  h5 : run (model rest) (original5 2621440).surfaceBody s4 = some s5
  h6 : run (model rest) (original6 2621440).surfaceBody s5 = some s6
  h7 : run (model rest) (original7 2621440).surfaceBody s6 = some s7

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest 524288 initial
  obtain ⟨s1,h1⟩ := original1Execution rest 163840 s0
  obtain ⟨s2,h2⟩ := original2Execution rest 640 2048 s1
  obtain ⟨s3,h3⟩ := original3Execution rest 2621440 s2
  obtain ⟨s4,h4⟩ := original4Execution rest 640 2048 s3
  obtain ⟨s5,h5⟩ := original5Execution rest 2621440 s4
  obtain ⟨s6,h6⟩ := original6Execution rest 2621440 s5
  obtain ⟨s7,h7⟩ := original7Execution rest 2621440 s6
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,h0,h1,h2,h3,h4,h5,h6,h7⟩

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : OriginalTrace rest initial) :
    run (model rest) originalSource.surfaceBody initial = some t.s7 := by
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
  rw [run_append,t.h6]
  simp only [Option.bind_some]
  exact t.h7

theorem original0_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original0 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vto_copy_2" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest n initial).property)
  rw [same]
  simp only [original0Execution]
  exact dense_frame n "vto_copy_2" _ _ q offset' outside
#axiomsClean original0_frame_run

theorem original1_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original1 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vto_copy_3" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest n initial).property)
  rw [same]
  simp only [original1Execution]
  exact dense_frame n "vto_copy_3" _ _ q offset' outside
#axiomsClean original1_frame_run

theorem original2_frame_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 rows cols).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vmm_2" ∨ rows*cols≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original2Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest rows cols initial).property)
  rw [same]
  simp only [original2Execution]
  exact FP.DenseTile.matrix_frame rows cols "vmm_2" _ _ q offset' outside
#axiomsClean original2_frame_run

theorem original3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vselect_backward" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  simp only [original3Execution]
  exact dense_frame n "vselect_backward" _ _ q offset' outside
#axiomsClean original3_frame_run

theorem original4_frame_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original4 rows cols).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vmm_3" ∨ rows*cols≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original4Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest rows cols initial).property)
  rw [same]
  simp only [original4Execution]
  exact FP.DenseTile.matrix_frame rows cols "vmm_3" _ _ q offset' outside
#axiomsClean original4_frame_run

theorem original5_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original5 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vselect_backward_1" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest n initial).property)
  rw [same]
  simp only [original5Execution]
  exact dense_frame n "vselect_backward_1" _ _ q offset' outside
#axiomsClean original5_frame_run

theorem original6_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original6 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vadd" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original6Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original6Execution rest n initial).property)
  rw [same]
  simp only [original6Execution]
  exact dense_frame n "vadd" _ _ q offset' outside
#axiomsClean original6_frame_run

theorem original7_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original7 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"out" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original7Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original7Execution rest n initial).property)
  rw [same]
  simp only [original7Execution]
  exact dense_frame n "out" _ _ q offset' outside
#axiomsClean original7_frame_run

#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  s5 : State Carrier
  h0 : run (model rest) (candidate0 2621440).surfaceBody initial = some s0
  h1 : run (model rest) (candidate1 640 2048).surfaceBody s0 = some s1
  h2 : run (model rest) (candidate2 640 2048 81920).surfaceBody s1 = some s2
  h3 : run (model rest) (candidate3 2621440).surfaceBody s2 = some s3
  h4 : run (model rest) (candidate4 2621440).surfaceBody s3 = some s4
  h5 : run (model rest) (candidate5 2621440).surfaceBody s4 = some s5

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution rest 2621440 initial
  obtain ⟨s1,h1⟩ := candidate1Execution rest 640 2048 s0
  obtain ⟨s2,h2⟩ := candidate2Execution rest 640 2048 81920 s1
  obtain ⟨s3,h3⟩ := candidate3Execution rest 2621440 s2
  obtain ⟨s4,h4⟩ := candidate4Execution rest 2621440 s3
  obtain ⟨s5,h5⟩ := candidate5Execution rest 2621440 s4
  exact ⟨s0,s1,s2,s3,s4,s5,h0,h1,h2,h3,h4,h5⟩

theorem candidate_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : CandidateTrace rest initial) :
    run (model rest) candidateSource.surfaceBody initial = some t.s5 := by
  rw [candidate_stages]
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

theorem candidate2_frame_run (rest : Algebra Carrier) (rows cols shift : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 rows cols shift).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"candidate_vmm_3" ∨ rows*cols≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate2Execution rest rows cols shift initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest rows cols shift initial).property)
  rw [same]
  simp only [candidate2Execution]
  exact FP.DenseTile.matrix_frame rows cols "candidate_vmm_3" _ _ q offset' outside
#axiomsClean candidate2_frame_run

theorem candidate3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"candidate_vstack" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  simp only [candidate3Execution]
  exact dense_frame n "candidate_vstack" _ _ q offset' outside
#axiomsClean candidate3_frame_run

theorem candidate4_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate4 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"candidate_vadd" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate4Execution rest n initial).property)
  rw [same]
  simp only [candidate4Execution]
  exact dense_frame n "candidate_vadd" _ _ q offset' outside
#axiomsClean candidate4_frame_run

theorem candidate5_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate5 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"out" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate5Execution rest n initial).property)
  rw [same]
  simp only [candidate5Execution]
  exact dense_frame n "out" _ _ q offset' outside
#axiomsClean candidate5_frame_run

#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem original0_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original0 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vto_copy_2" i.val = Cell.mk .real (widen rest (Cell.read .bf16 (initial.mem "input0" ((i.val/2048%256)*2048+i.val%2048)))) := by
  have same : final=(original0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest n initial).property)
  rw [same]
  exact original0_at rest n initial i
#axiomsClean original0_at_run

theorem original1_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original1 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vto_copy_3" i.val = Cell.mk .real (widen rest (Cell.read .bf16 (initial.mem "input1" ((i.val/640%256)*640+i.val%640)))) := by
  have same : final=(original1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest n initial).property)
  rw [same]
  exact original1_at rest n initial i
#axiomsClean original1_at_run

theorem original3_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vselect_backward" i.val = Cell.mk .real (if groupIndex i.val=1 then (Cell.read .real (initial.mem "vmm_2" (localIndex i.val))) else FP.Value.zero .fp32) := by
  have same : final=(original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  exact original3_at rest n initial i
#axiomsClean original3_at_run

theorem original5_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original5 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vselect_backward_1" i.val = Cell.mk .real (if groupIndex i.val=0 then (Cell.read .real (initial.mem "vmm_3" (localIndex i.val))) else FP.Value.zero .fp32) := by
  have same : final=(original5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest n initial).property)
  rw [same]
  exact original5_at rest n initial i
#axiomsClean original5_at_run

theorem original6_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original6 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vadd" i.val = Cell.mk .real (FP.add .ieeeValue (Cell.read .real (initial.mem "vselect_backward" (fullIndex i.val))) (Cell.read .real (initial.mem "vselect_backward_1" (fullIndex i.val)))) := by
  have same : final=(original6Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original6Execution rest n initial).property)
  rw [same]
  exact original6_at rest n initial i
#axiomsClean original6_at_run

theorem original7_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original7 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "out" i.val = Cell.mk .real ((Cell.read .real (initial.mem "vadd" (fullIndex i.val)))) := by
  have same : final=(original7Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original7Execution rest n initial).property)
  rw [same]
  exact original7_at rest n initial i
#axiomsClean original7_at_run

theorem candidate3_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vstack" i.val = Cell.mk .real (if groupIndex i.val=0 then (Cell.read .real (initial.mem "candidate_vmm_2" (localIndex i.val))) else (Cell.read .real (initial.mem "candidate_vmm_3" (localIndex i.val)))) := by
  have same : final=(candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  exact candidate3_at rest n initial i
#axiomsClean candidate3_at_run

theorem candidate4_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate4 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vadd" i.val = Cell.mk .real (FP.add .ieeeValue (FP.Value.zero .fp32) (Cell.read .real (initial.mem "candidate_vstack" (fullIndex i.val)))) := by
  have same : final=(candidate4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate4Execution rest n initial).property)
  rw [same]
  exact candidate4_at rest n initial i
#axiomsClean candidate4_at_run

theorem candidate5_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate5 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "out" i.val = Cell.mk .real ((Cell.read .real (initial.mem "candidate_vadd" (fullIndex i.val)))) := by
  have same : final=(candidate5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate5Execution rest n initial).property)
  rw [same]
  exact candidate5_at rest n initial i
#axiomsClean candidate5_at_run

theorem original2_at_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 rows cols).surfaceBody initial = some final) (i : Fin (rows*cols)) :
    final.mem "vmm_2" i.val = Cell.mk .real
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
        .fp32 .fp32 [] (copiedLeft initial 1 rows) (copiedRight initial 1 cols)
        (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) := by
  have same : final=(original2Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest rows cols initial).property)
  rw [same]
  exact original2_at rest rows cols initial i
#axiomsClean original2_at_run

theorem original4_at_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original4 rows cols).surfaceBody initial = some final) (i : Fin (rows*cols)) :
    final.mem "vmm_3" i.val = Cell.mk .real
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
        .fp32 .fp32 [] (copiedLeft initial 0 rows) (copiedRight initial 0 cols)
        (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) := by
  have same : final=(original4Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest rows cols initial).property)
  rw [same]
  exact original4_at rest rows cols initial i
#axiomsClean original4_at_run

theorem candidate1_at_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 rows cols).surfaceBody initial = some final) (i : Fin (rows*cols)) :
    final.mem "candidate_vmm_2" i.val = Cell.mk .real
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
        .bf16 .bf16 [] (rawLeft initial 0 rows) (rawRight initial 0 cols)
        (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) := by
  have same : final=(candidate1Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest rows cols initial).property)
  rw [same]
  exact candidate1_at rest rows cols initial i
#axiomsClean candidate1_at_run

theorem candidate2_at_run (rest : Algebra Carrier) (rows cols shift : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 rows cols shift).surfaceBody initial = some final) (i : Fin (rows*cols)) :
    final.mem "candidate_vmm_3" i.val = Cell.mk .real
      (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
        .bf16 .bf16 [] (rawLeft initial shift rows) (rawRight initial 1 cols)
        (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) := by
  have same : final=(candidate2Execution rest rows cols shift initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest rows cols shift initial).property)
  rw [same]
  exact candidate2_at rest rows cols shift initial i
#axiomsClean candidate2_at_run

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem original_copies (rest : Algebra Carrier) (initial : State Carrier)
    (t : OriginalTrace rest initial) :
    (∀ i : Fin 524288, Cell.read .real (t.s1.mem "vto_copy_2" i.val) =
      widen rest (Cell.read .bf16 (initial.mem "input0" i.val))) ∧
    (∀ i : Fin 163840, Cell.read .real (t.s1.mem "vto_copy_3" i.val) =
      widen rest (Cell.read .bf16 (initial.mem "input1" i.val))) := by
  constructor
  · intro i
    rw [original1_frame_run rest 163840 t.s0 t.s1 t.h1 "vto_copy_2" i.val (Or.inl (by decide)),
      original0_at_run rest 524288 initial t.s0 t.h0 i,copyIndex0]
    exact Cell.read_same _ _
  · intro i
    rw [original1_at_run rest 163840 t.s0 t.s1 t.h1 i,copyIndex1,
      original0_frame_run rest 524288 initial t.s0 t.h0 "input1" i.val (Or.inl (by decide))]
    exact Cell.read_same _ _

theorem original_later_copies (rest : Algebra Carrier) (initial : State Carrier)
    (t : OriginalTrace rest initial) :
    (∀ i : Fin 524288, Cell.read .real (t.s3.mem "vto_copy_2" i.val) =
      widen rest (Cell.read .bf16 (initial.mem "input0" i.val))) ∧
    (∀ i : Fin 163840, Cell.read .real (t.s3.mem "vto_copy_3" i.val) =
      widen rest (Cell.read .bf16 (initial.mem "input1" i.val))) := by
  constructor
  · intro i
    rw [original3_frame_run rest 2621440 t.s2 t.s3 t.h3 "vto_copy_2" i.val (Or.inl (by decide)),
      original2_frame_run rest 640 2048 t.s1 t.s2 t.h2 "vto_copy_2" i.val (Or.inl (by decide))]
    exact (original_copies rest initial t).1 i
  · intro i
    rw [original3_frame_run rest 2621440 t.s2 t.s3 t.h3 "vto_copy_3" i.val (Or.inl (by decide)),
      original2_frame_run rest 640 2048 t.s1 t.s2 t.h2 "vto_copy_3" i.val (Or.inl (by decide))]
    exact (original_copies rest initial t).2 i

theorem candidate_inputs0 (rest : Algebra Carrier) (initial : State Carrier)
    (t : CandidateTrace rest initial) (q : RegionName) (h : q≠"candidate_vmul") (k : Nat) :
    t.s0.mem q k = initial.mem q k :=
  candidate0_frame_run rest 2621440 initial t.s0 t.h0 q k (Or.inl h)

theorem candidate_inputs1 (rest : Algebra Carrier) (initial : State Carrier)
    (t : CandidateTrace rest initial) (q : RegionName)
    (h0 : q≠"candidate_vmul") (h1 : q≠"candidate_vmm_2") (k : Nat) :
    t.s1.mem q k = initial.mem q k := by
  rw [candidate1_frame_run rest 640 2048 t.s0 t.s1 t.h1 q k (Or.inl h1)]
  exact candidate_inputs0 rest initial t q h0 k

theorem first_dot_equal (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (c : CandidateTrace rest initial) (i : Fin 1310720) :
    o.s4.mem "vmm_3" i.val = c.s1.mem "candidate_vmm_2" i.val := by
  have copies0 : ∀ k : Fin 524288, Cell.read .real (o.s3.mem "vto_copy_2" k.val) =
      widen rest (Cell.read .bf16 (c.s0.mem "input0" k.val)) := by
    intro k
    rw [candidate_inputs0 rest initial c "input0" (by decide)]
    exact (original_later_copies rest initial o).1 k
  have copies1 : ∀ k : Fin 163840, Cell.read .real (o.s3.mem "vto_copy_3" k.val) =
      widen rest (Cell.read .bf16 (c.s0.mem "input1" k.val)) := by
    intro k
    rw [candidate_inputs0 rest initial c "input1" (by decide)]
    exact (original_later_copies rest initial o).2 k
  have arrays := dot_copies_eq rest o.s3 c.s0 (0 : Fin 2) copies0 copies1
  rw [original4_at_run rest 640 2048 o.s3 o.s4 o.h4 i,
    candidate1_at_run rest 640 2048 c.s0 c.s1 c.h1 i]
  exact congrArg (Cell.mk .real) (congrFun arrays (FP.DenseTile.matrixIndex 640 2048 i.val i.isLt))

theorem second_dot_equal (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (c : CandidateTrace rest initial) (i : Fin 1310720) :
    o.s2.mem "vmm_2" i.val = c.s2.mem "candidate_vmm_3" i.val := by
  have copies0 : ∀ k : Fin 524288, Cell.read .real (o.s1.mem "vto_copy_2" k.val) =
      widen rest (Cell.read .bf16 (c.s1.mem "input0" k.val)) := by
    intro k
    rw [candidate_inputs1 rest initial c "input0" (by decide) (by decide)]
    exact (original_copies rest initial o).1 k
  have copies1 : ∀ k : Fin 163840, Cell.read .real (o.s1.mem "vto_copy_3" k.val) =
      widen rest (Cell.read .bf16 (c.s1.mem "input1" k.val)) := by
    intro k
    rw [candidate_inputs1 rest initial c "input1" (by decide) (by decide)]
    exact (original_copies rest initial o).2 k
  have arrays := dot_copies_eq rest o.s1 c.s1 (1 : Fin 2) copies0 copies1
  rw [original2_at_run rest 640 2048 o.s1 o.s2 o.h2 i,
    candidate2_at_run rest 640 2048 81920 c.s1 c.s2 c.h2 i]
  exact congrArg (Cell.mk .real) (congrFun arrays (FP.DenseTile.matrixIndex 640 2048 i.val i.isLt))

theorem original_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (i : Fin 2621440) :
    o.s7.mem "out" i.val = Cell.mk .real
      (FP.add .ieeeValue
        (if groupIndex i.val=1 then Cell.read .real (o.s2.mem "vmm_2" (localIndex i.val)) else .zero .fp32)
        (if groupIndex i.val=0 then Cell.read .real (o.s4.mem "vmm_3" (localIndex i.val)) else .zero .fp32)) := by
  rw [original7_at_run rest 2621440 o.s6 o.s7 o.h7 i,fullIndex_eq,
    original6_at_run rest 2621440 o.s5 o.s6 o.h6 i,fullIndex_eq]
  simp only [Cell.read_same]
  rw [original5_frame_run rest 2621440 o.s4 o.s5 o.h5 "vselect_backward" i.val (Or.inl (by decide)),
    original4_frame_run rest 640 2048 o.s3 o.s4 o.h4 "vselect_backward" i.val (Or.inl (by decide)),
    original3_at_run rest 2621440 o.s2 o.s3 o.h3 i,
    original5_at_run rest 2621440 o.s4 o.s5 o.h5 i]
  simp only [Cell.read_same]

theorem candidate_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (c : CandidateTrace rest initial) (i : Fin 2621440) :
    c.s5.mem "out" i.val = Cell.mk .real
      (FP.add .ieeeValue (.zero .fp32)
        (if groupIndex i.val=0 then Cell.read .real (c.s1.mem "candidate_vmm_2" (localIndex i.val))
          else Cell.read .real (c.s2.mem "candidate_vmm_3" (localIndex i.val)))) := by
  rw [candidate5_at_run rest 2621440 c.s4 c.s5 c.h5 i,fullIndex_eq,
    candidate4_at_run rest 2621440 c.s3 c.s4 c.h4 i,fullIndex_eq]
  simp only [Cell.read_same]
  rw [candidate3_at_run rest 2621440 c.s2 c.s3 c.h3 i,
    candidate2_frame_run rest 640 2048 81920 c.s1 c.s2 c.h2 "candidate_vmm_2" (localIndex i.val) (Or.inl (by decide))]
  simp only [Cell.read_same]

theorem outputs_equal (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (c : CandidateTrace rest initial) (i : Fin 2621440) :
    o.s7.mem "out" i.val=c.s5.mem "out" i.val := by
  have first := first_dot_equal rest initial o c ⟨localIndex i.val,localIndex_bound _⟩
  have second := second_dot_equal rest initial o c ⟨localIndex i.val,localIndex_bound _⟩
  rw [original_trace_output rest initial o i,candidate_trace_output rest initial c i,first,second]
  have h := groupIndex_bound i.val
  by_cases hg : groupIndex i.val=0
  · simp only [hg,show ¬(0 : Nat)=1 by decide,ite_false,ite_true]
  · have hg1 : groupIndex i.val=1 := by omega
    simp only [hg1,show ¬(1 : Nat)=0 by decide,ite_true,ite_false]
    exact congrArg (Cell.mk .real) (FP.ScalarOpsLaws.add_comm .ieeeValue _ _)

#axiomsClean original_copies
#axiomsClean original_later_copies
#axiomsClean candidate_inputs0
#axiomsClean candidate_inputs1
#axiomsClean first_dot_equal
#axiomsClean second_dot_equal
#axiomsClean original_trace_output
#axiomsClean candidate_trace_output
#axiomsClean outputs_equal
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original0_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 524288≤bounds "input0")
    (hw : n≤bounds "vto_copy_2") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original0 n).surfaceBody initial := by
  simp [original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 256) * 2048) + (i.val % 2048)) < bounds "input0" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original1_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input1")
    (hw : n≤bounds "vto_copy_3") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original1 n).surfaceBody initial := by
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 640) % 256) * 640) + (i.val % 640)) < bounds "input1" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original2_safe (rest : Algebra Carrier) (rows cols : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "vto_copy_3") (hr1 : 524288≤bounds "vto_copy_2")
    (hw : rows*cols≤bounds "vmm_2") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original2 rows cols).surfaceBody initial := by
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : ((((k.val + 128) % 256) * 640) + (i.val % 640)) < bounds "vto_copy_3" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : ((((i.val + 128) % 256) * 2048) + (k.val % 2048)) < bounds "vto_copy_2" := by omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem original3_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 1310720≤bounds "vmm_2")
    (hw : n≤bounds "vselect_backward") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original3 n).surfaceBody initial := by
  simp [original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "vmm_2" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original4_safe (rest : Algebra Carrier) (rows cols : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "vto_copy_3") (hr1 : 524288≤bounds "vto_copy_2")
    (hw : rows*cols≤bounds "vmm_3") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original4 rows cols).surfaceBody initial := by
  simp [original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : (((k.val % 256) * 640) + (i.val % 640)) < bounds "vto_copy_3" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 256) * 2048) + (k.val % 2048)) < bounds "vto_copy_2" := by omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem original5_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 1310720≤bounds "vmm_3")
    (hw : n≤bounds "vselect_backward_1") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original5 n).surfaceBody initial := by
  simp [original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "vmm_3" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original6_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 2621440≤bounds "vselect_backward") (hr1 : 2621440≤bounds "vselect_backward_1")
    (hw : n≤bounds "vadd") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original6 n).surfaceBody initial := by
  simp [original6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "vselect_backward" := by omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "vselect_backward_1" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original7_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 2621440≤bounds "vadd")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original7 n).surfaceBody initial := by
  simp [original7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "vadd" := by omega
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
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "parameter0" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem candidate1_safe (rest : Algebra Carrier) (rows cols : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input1") (hr1 : 524288≤bounds "input0")
    (hw : rows*cols≤bounds "candidate_vmm_2") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate1 rows cols).surfaceBody initial := by
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : ((((((k.val * 640) + i.val) / 640) % 256) * 640) + (((k.val * 640) + i.val) % 640)) < bounds "input1" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 256) * 2048) + (k.val % 2048)) < bounds "input0" := by omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem candidate2_safe (rest : Algebra Carrier) (rows cols shift : Nat)
    (bounds : RegionName → Nat) (hr0 : 163840≤bounds "input1") (hr1 : 524288≤bounds "input0")
    (hw : rows*cols≤bounds "candidate_vmm_3") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate2 rows cols shift).surfaceBody initial := by
  simp [candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : ((((((k.val * 640) + i.val + shift) / 640) % 256) * 640) + (((k.val * 640) + i.val + shift) % 640)) < bounds "input1" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : ((((i.val + 128) % 256) * 2048) + (k.val % 2048)) < bounds "input0" := by omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem candidate3_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 1310720≤bounds "candidate_vmm_2") (hr1 : 1310720≤bounds "candidate_vmm_3")
    (hw : n≤bounds "candidate_vstack") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate3 n).surfaceBody initial := by
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "candidate_vmm_2" := by omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "candidate_vmm_3" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem candidate4_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 2621440≤bounds "candidate_vstack")
    (hw : n≤bounds "candidate_vadd") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate4 n).surfaceBody initial := by
  simp [candidate4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "candidate_vstack" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem candidate5_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 2621440≤bounds "candidate_vadd")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate5 n).surfaceBody initial := by
  simp [candidate5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 1310720) % 2) * 1310720) + (((i.val / 2048) % 640) * 2048) + (i.val % 2048)) < bounds "candidate_vadd" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (h0 : 524288≤bounds "input0")
    (h1 : 163840≤bounds "input1")
    (h2 : 2621440≤bounds "parameter0")
    (h3 : 524288≤bounds "vto_copy_2")
    (h4 : 163840≤bounds "vto_copy_3")
    (h5 : 1310720≤bounds "vmm_2")
    (h6 : 2621440≤bounds "vselect_backward")
    (h7 : 1310720≤bounds "vmm_3")
    (h8 : 2621440≤bounds "vselect_backward_1")
    (h9 : 2621440≤bounds "vadd")
    (h10 : 2621440≤bounds "out")
    (initial : State Carrier) (t : OriginalTrace rest initial) :
    Safety.traceSafeList (model rest) bounds originalSource.surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe rest 524288 bounds h0 h3 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe rest 163840 bounds h1 h4 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe rest 640 2048 bounds h4 h3 h5 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨original3_safe rest 2621440 bounds h5 h6 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨original4_safe rest 640 2048 bounds h4 h3 h7 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨original5_safe rest 2621440 bounds h7 h8 t.s4,?_⟩
  intro z5 hz5
  have eq5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  rw [Safety.traceSafeList_append]
  refine ⟨original6_safe rest 2621440 bounds h6 h8 h9 t.s5,?_⟩
  intro z6 hz6
  have eq6 : z6=t.s6 := Option.some.inj (hz6.symm.trans t.h6)
  subst z6
  exact original7_safe rest 2621440 bounds h9 h10 t.s6

theorem candidate_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (h0 : 524288≤bounds "input0")
    (h1 : 163840≤bounds "input1")
    (h2 : 2621440≤bounds "parameter0")
    (h3 : 2621440≤bounds "candidate_vmul")
    (h4 : 1310720≤bounds "candidate_vmm_2")
    (h5 : 1310720≤bounds "candidate_vmm_3")
    (h6 : 2621440≤bounds "candidate_vstack")
    (h7 : 2621440≤bounds "candidate_vadd")
    (h8 : 2621440≤bounds "out")
    (initial : State Carrier) (t : CandidateTrace rest initial) :
    Safety.traceSafeList (model rest) bounds candidateSource.surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe rest 2621440 bounds h2 h3 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe rest 640 2048 bounds h1 h0 h4 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe rest 640 2048 81920 bounds h1 h0 h5 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨candidate3_safe rest 2621440 bounds h4 h5 h6 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨candidate4_safe rest 2621440 bounds h6 h7 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  exact candidate5_safe rest 2621440 bounds h7 h8 t.s4

#axiomsClean original0_safe

#axiomsClean original1_safe

#axiomsClean original2_safe

#axiomsClean original3_safe

#axiomsClean original4_safe

#axiomsClean original5_safe

#axiomsClean original6_safe

#axiomsClean original7_safe

#axiomsClean original_trace_safe

#axiomsClean candidate0_safe

#axiomsClean candidate1_safe

#axiomsClean candidate2_safe

#axiomsClean candidate3_safe

#axiomsClean candidate4_safe

#axiomsClean candidate5_safe

#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

abbrev io := VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.IO.FP.io Carrier
abbrev admissible := @VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.IO.FP.admissible Carrier

def source (candidate : Bool) : ComputeKernel :=
  if candidate then candidateSource else originalSource

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : io.Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram io (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.fp32]

theorem original_trace_frame (rest : Algebra Carrier) (initial : State Carrier)
    (t : OriginalTrace rest initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"vto_copy_2" ∨ 524288≤offset)
    (h1 : q≠"vto_copy_3" ∨ 163840≤offset)
    (h2 : q≠"vmm_2" ∨ 1310720≤offset)
    (h3 : q≠"vselect_backward" ∨ 2621440≤offset)
    (h4 : q≠"vmm_3" ∨ 1310720≤offset)
    (h5 : q≠"vselect_backward_1" ∨ 2621440≤offset)
    (h6 : q≠"vadd" ∨ 2621440≤offset)
    (h7 : q≠"out" ∨ 2621440≤offset)
    : t.s7.mem q offset=initial.mem q offset := by
  rw [original7_frame_run rest 2621440 t.s6 t.s7 t.h7 q offset h7]
  rw [original6_frame_run rest 2621440 t.s5 t.s6 t.h6 q offset h6]
  rw [original5_frame_run rest 2621440 t.s4 t.s5 t.h5 q offset h5]
  rw [original4_frame_run rest 640 2048 t.s3 t.s4 t.h4 q offset h4]
  rw [original3_frame_run rest 2621440 t.s2 t.s3 t.h3 q offset h3]
  rw [original2_frame_run rest 640 2048 t.s1 t.s2 t.h2 q offset h2]
  rw [original1_frame_run rest 163840 t.s0 t.s1 t.h1 q offset h1]
  rw [original0_frame_run rest 524288 initial t.s0 t.h0 q offset h0]
#axiomsClean original_trace_frame

theorem candidate_trace_frame (rest : Algebra Carrier) (initial : State Carrier)
    (t : CandidateTrace rest initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"candidate_vmul" ∨ 2621440≤offset)
    (h1 : q≠"candidate_vmm_2" ∨ 1310720≤offset)
    (h2 : q≠"candidate_vmm_3" ∨ 1310720≤offset)
    (h3 : q≠"candidate_vstack" ∨ 2621440≤offset)
    (h4 : q≠"candidate_vadd" ∨ 2621440≤offset)
    (h5 : q≠"out" ∨ 2621440≤offset)
    : t.s5.mem q offset=initial.mem q offset := by
  rw [candidate5_frame_run rest 2621440 t.s4 t.s5 t.h5 q offset h5]
  rw [candidate4_frame_run rest 2621440 t.s3 t.s4 t.h4 q offset h4]
  rw [candidate3_frame_run rest 2621440 t.s2 t.s3 t.h3 q offset h3]
  rw [candidate2_frame_run rest 640 2048 81920 t.s1 t.s2 t.h2 q offset h2]
  rw [candidate1_frame_run rest 640 2048 t.s0 t.s1 t.h1 q offset h1]
  rw [candidate0_frame_run rest 2621440 initial t.s0 t.h0 q offset h0]
#axiomsClean candidate_trace_frame

theorem equivalent (rest : Algebra Carrier)
    (allowed : io.Inputs → Prop) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false allowed domain ≡[R] pipeline rest Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds boundedIO initial _
  change io.InBounds bounds vals at boundedIO
  have hinput0 : 524288≤bounds "input0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "input0" :=
      boundedIO.2.1 (0 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hinput1 : 163840≤bounds "input1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "input1" :=
      boundedIO.2.1 (1 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hparameter0 : 2621440≤bounds "parameter0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2621440] (i,PUnit.unit) < bounds "parameter0" :=
      boundedIO.2.1 (2 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hout : 2621440≤bounds "out" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2621440] (i,PUnit.unit) < bounds "out" :=
      boundedIO.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvto_copy_2 : 524288≤bounds "vto_copy_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vto_copy_2" :=
      boundedIO.2.2.2 (0 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvto_copy_3 : 163840≤bounds "vto_copy_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [163840] (i,PUnit.unit) < bounds "vto_copy_3" :=
      boundedIO.2.2.2 (1 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmm_2 : 1310720≤bounds "vmm_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1310720] (i,PUnit.unit) < bounds "vmm_2" :=
      boundedIO.2.2.2 (2 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvselect_backward : 2621440≤bounds "vselect_backward" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2621440] (i,PUnit.unit) < bounds "vselect_backward" :=
      boundedIO.2.2.2 (3 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmm_3 : 1310720≤bounds "vmm_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1310720] (i,PUnit.unit) < bounds "vmm_3" :=
      boundedIO.2.2.2 (4 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvselect_backward_1 : 2621440≤bounds "vselect_backward_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2621440] (i,PUnit.unit) < bounds "vselect_backward_1" :=
      boundedIO.2.2.2 (5 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvadd : 2621440≤bounds "vadd" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2621440] (i,PUnit.unit) < bounds "vadd" :=
      boundedIO.2.2.2 (6 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmul : 2621440≤bounds "candidate_vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2621440] (i,PUnit.unit) < bounds "candidate_vmul" :=
      boundedIO.2.2.2 (7 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmm_2 : 1310720≤bounds "candidate_vmm_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1310720] (i,PUnit.unit) < bounds "candidate_vmm_2" :=
      boundedIO.2.2.2 (8 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmm_3 : 1310720≤bounds "candidate_vmm_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1310720] (i,PUnit.unit) < bounds "candidate_vmm_3" :=
      boundedIO.2.2.2 (9 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vstack : 2621440≤bounds "candidate_vstack" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2621440] (i,PUnit.unit) < bounds "candidate_vstack" :=
      boundedIO.2.2.2 (10 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vadd : 2621440≤bounds "candidate_vadd" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [2621440] (i,PUnit.unit) < bounds "candidate_vadd" :=
      boundedIO.2.2.2 (11 : Fin 12) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial initial
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest seed) := ⟨originalTrace rest seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest seed) := ⟨candidateTrace rest seed⟩
  refine ⟨?_,?_,left.s7,right.s5,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact original_trace_safe rest bounds hinput0 hinput1 hparameter0 hvto_copy_2 hvto_copy_3 hvmm_2 hvselect_backward hvmm_3 hvselect_backward_1 hvadd hout seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact candidate_trace_safe rest bounds hinput0 hinput1 hparameter0 hcandidate_vmul hcandidate_vmm_2 hcandidate_vmm_3 hcandidate_vstack hcandidate_vadd hout seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      original_trace_run rest seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      candidate_trace_run rest seed right
  · intro o j _
    have only : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s7.mem "out" (TileShape.linearIndex [2621440] j)) =
      mapCell id (right.s5.mem "out" (TileShape.linearIndex [2621440] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (outputs_equal rest seed left right j.1)
  · intro q offset outside
    change io.Outside vals q offset at outside
    have ovto_copy_2 := outside_of_lanes (n := 524288) q "vto_copy_2" offset fun i => by
      have h : q≠"vto_copy_2" ∨ offset≠TileShape.linearIndex [524288] (i,PUnit.unit) :=
        outside.2 (0 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovto_copy_3 := outside_of_lanes (n := 163840) q "vto_copy_3" offset fun i => by
      have h : q≠"vto_copy_3" ∨ offset≠TileShape.linearIndex [163840] (i,PUnit.unit) :=
        outside.2 (1 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovmm_2 := outside_of_lanes (n := 1310720) q "vmm_2" offset fun i => by
      have h : q≠"vmm_2" ∨ offset≠TileShape.linearIndex [1310720] (i,PUnit.unit) :=
        outside.2 (2 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovselect_backward := outside_of_lanes (n := 2621440) q "vselect_backward" offset fun i => by
      have h : q≠"vselect_backward" ∨ offset≠TileShape.linearIndex [2621440] (i,PUnit.unit) :=
        outside.2 (3 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovmm_3 := outside_of_lanes (n := 1310720) q "vmm_3" offset fun i => by
      have h : q≠"vmm_3" ∨ offset≠TileShape.linearIndex [1310720] (i,PUnit.unit) :=
        outside.2 (4 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovselect_backward_1 := outside_of_lanes (n := 2621440) q "vselect_backward_1" offset fun i => by
      have h : q≠"vselect_backward_1" ∨ offset≠TileShape.linearIndex [2621440] (i,PUnit.unit) :=
        outside.2 (5 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovadd := outside_of_lanes (n := 2621440) q "vadd" offset fun i => by
      have h : q≠"vadd" ∨ offset≠TileShape.linearIndex [2621440] (i,PUnit.unit) :=
        outside.2 (6 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 2621440) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [2621440] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      original_trace_frame rest seed left q offset ovto_copy_2 ovto_copy_3 ovmm_2 ovselect_backward ovmm_3 ovselect_backward_1 ovadd oout
  · intro q offset outside
    change io.Outside vals q offset at outside
    have ocandidate_vmul := outside_of_lanes (n := 2621440) q "candidate_vmul" offset fun i => by
      have h : q≠"candidate_vmul" ∨ offset≠TileShape.linearIndex [2621440] (i,PUnit.unit) :=
        outside.2 (7 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vmm_2 := outside_of_lanes (n := 1310720) q "candidate_vmm_2" offset fun i => by
      have h : q≠"candidate_vmm_2" ∨ offset≠TileShape.linearIndex [1310720] (i,PUnit.unit) :=
        outside.2 (8 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vmm_3 := outside_of_lanes (n := 1310720) q "candidate_vmm_3" offset fun i => by
      have h : q≠"candidate_vmm_3" ∨ offset≠TileShape.linearIndex [1310720] (i,PUnit.unit) :=
        outside.2 (9 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vstack := outside_of_lanes (n := 2621440) q "candidate_vstack" offset fun i => by
      have h : q≠"candidate_vstack" ∨ offset≠TileShape.linearIndex [2621440] (i,PUnit.unit) :=
        outside.2 (10 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vadd := outside_of_lanes (n := 2621440) q "candidate_vadd" offset fun i => by
      have h : q≠"candidate_vadd" ∨ offset≠TileShape.linearIndex [2621440] (i,PUnit.unit) :=
        outside.2 (11 : Fin 12) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 2621440) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [2621440] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      candidate_trace_frame rest seed right q offset ocandidate_vmul ocandidate_vmm_2 ocandidate_vmm_3 ocandidate_vstack ocandidate_vadd oout

#axiomsClean equivalent
end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
