import bench.pretrain_kernels.tasks.local_deepgemm_grouped_accum_wgrad.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_wgrad_accum.Proofs.FP.WordLaws
import bench.support.FP.DenseTile
import bench.pretrain_kernels.tasks.local_wgrad_accum.IO

namespace VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Carrier := VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph.Carrier
noncomputable def supplied (rest : Algebra Carrier) : Algebra Carrier :=
  {rest with literal := fun p d x => if x=16 then FP.Value.ofBits .fp32 0x41800000 else rest.literal p d x}
abbrev base (rest : Algebra Carrier) := VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph.base (supplied rest)
abbrev model (rest : Algebra Carrier) := VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph.model (supplied rest)

theorem model_mul (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary none .real .mul a b = FP.mul .ieeeValue a b := rfl

theorem literal_sixteen (rest : Algebra Carrier) :
    (model rest).literal none .real 16 = FP.Value.ofBits .fp32 0x41800000 := by
  norm_num [model,supplied,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph.model,
    VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph.base,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    Algebra.withDefaultPrecision,resolvePrecision,FP.Software.scalarFP32,FP.Software.fp32Context,
    FP.ScalarOpsLaws.one,FP.Format.fractionBits]

theorem literal_one (rest : Algebra Carrier) :
    (model rest).literal none .real 1 = FP.ScalarOpsLaws.one .fp32 := by
  norm_num [model,supplied,VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph.model,
    VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph.base,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    Algebra.withDefaultPrecision,resolvePrecision,FP.Software.scalarFP32,FP.Software.fp32Context,
    FP.ScalarOpsLaws.one,FP.Format.fractionBits]

theorem product_one (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary none .real .mul ((model rest).binary none .real .mul a b)
      ((model rest).literal none .real 1) = (model rest).binary none .real .mul a b := by
  simp only [model_mul,literal_one,VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph.WordResults.mul_result_one]

theorem model_mul_explicit (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary (some .fp32) .real .mul a b = FP.mul .ieeeValue a b := rfl
theorem literal_sixteen_explicit (rest : Algebra Carrier) :
    (model rest).literal (some .fp32) .real 16 = FP.Value.ofBits .fp32 0x41800000 := literal_sixteen rest
theorem literal_one_explicit (rest : Algebra Carrier) :
    (model rest).literal (some .fp32) .real 1 = FP.ScalarOpsLaws.one .fp32 := literal_one rest
#axiomsClean model_mul_explicit
#axiomsClean literal_sixteen_explicit
#axiomsClean literal_one_explicit
#axiomsClean model_mul
#axiomsClean literal_sixteen
#axiomsClean literal_one
#axiomsClean product_one
end
end VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def originalSource : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let vmm_ptr : RegionName := "vmm"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r0_z = tl.arange($(12582912))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(2048)) % $(6144)) * $(2048)) + (r0_z % $(2048))), dtype=tl.float32) * 16.0)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(12582912)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
    r1_row = tl.arange($(6144))
    r1_col = tl.arange($(2048))
    r1_lane = tl.arange($(256))
    r1_left = tl.load($(input1_ptr) + (((r1_lane[None, :] % $(256)) * $(6144)) + (r1_row[:, None] % $(6144))), dtype=tl.bfloat16)
    r1_right = tl.load($(input0_ptr) + (((r1_lane[:, None] % $(256)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.float32)
    tl.store($(vmm_ptr) + ((r1_row[:, None] * $(2048)) + r1_col[None, :]), r1_value)
    r2_z = tl.arange($(12582912))
    r2_value = (tl.load($(vmul_ptr) + ((((r2_z / $(2048)) % $(6144)) * $(2048)) + (r2_z % $(2048))), dtype=tl.float32) + tl.load($(vmm_ptr) + ((((r2_z / $(2048)) % $(6144)) * $(2048)) + (r2_z % $(2048))), dtype=tl.float32))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(12582912)])
    tl.store($(vadd_ptr) + r2_z, r2_value)
    z = tl.arange($(12582912))
    value = tl.load($(vadd_ptr) + ((((z / $(2048)) % $(6144)) * $(2048)) + (z % $(2048))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(12582912)])
    tl.store($(out_ptr) + z, value)
  }

def original0 (n : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r0_z = tl.arange($(n))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(2048)) % $(6144)) * $(2048)) + (r0_z % $(2048))), dtype=tl.float32) * 16.0)
    r0_value = r0_value.to(tl.float32)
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
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original0Execution

def original1 (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let vmm_ptr : RegionName := "vmm"
  triton {
    r1_row = tl.arange($(rows))
    r1_col = tl.arange($(cols))
    r1_lane = tl.arange($(256))
    r1_left = tl.load($(input1_ptr) + (((r1_lane[None, :] % $(256)) * $(6144)) + (r1_row[:, None] % $(6144))), dtype=tl.bfloat16)
    r1_right = tl.load($(input0_ptr) + (((r1_lane[:, None] % $(256)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value.to(tl.float32)
    tl.store($(vmm_ptr) + ((r1_row[:, None] * $(cols)) + r1_col[None, :]), r1_value)
  }

def original1Execution (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original1 rows cols).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original1Execution

def original2 (n : Nat) : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vmm_ptr : RegionName := "vmm"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r2_z = tl.arange($(n))
    r2_value = (tl.load($(vmul_ptr) + ((((r2_z / $(2048)) % $(6144)) * $(2048)) + (r2_z % $(2048))), dtype=tl.float32) + tl.load($(vmm_ptr) + ((((r2_z / $(2048)) % $(6144)) * $(2048)) + (r2_z % $(2048))), dtype=tl.float32))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(vadd_ptr) + r2_z, r2_value)
  }

def original2Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original2 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean original2Execution

def original3 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vadd_ptr : RegionName := "vadd"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vadd_ptr) + ((((z / $(2048)) % $(6144)) * $(2048)) + (z % $(2048))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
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

theorem original_stages : originalSource.surfaceBody =
    (original0 12582912).surfaceBody ++ ((original1 6144 2048).surfaceBody ++ ((original2 12582912).surfaceBody ++ ((original3 12582912).surfaceBody))) := by rfl
#axiomsClean original_stages

def candidateSource : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vaddmm_ptr : RegionName := "candidate_vaddmm"
  triton {
    r0_z = tl.arange($(12582912))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(2048)) % $(6144)) * $(2048)) + (r0_z % $(2048))), dtype=tl.float32) * 16.0)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(12582912)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
    r1_row = tl.arange($(6144))
    r1_col = tl.arange($(2048))
    r1_lane = tl.arange($(256))
    r1_left = tl.load($(input1_ptr) + (((r1_lane[None, :] % $(256)) * $(6144)) + (r1_row[:, None] % $(6144))), dtype=tl.bfloat16)
    r1_right = tl.load($(input0_ptr) + (((r1_lane[:, None] % $(256)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value + tl.load($(candidate_vmul_ptr) + (((r1_row[:, None] % $(6144)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.float32) * 1.0
    r1_value = r1_value.to(tl.float32)
    tl.store($(candidate_vaddmm_ptr) + ((r1_row[:, None] * $(2048)) + r1_col[None, :]), r1_value)
    z = tl.arange($(12582912))
    value = tl.load($(candidate_vaddmm_ptr) + ((((z / $(2048)) % $(6144)) * $(2048)) + (z % $(2048))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(12582912)])
    tl.store($(out_ptr) + z, value)
  }

def candidate0 (n : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(n))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(2048)) % $(6144)) * $(2048)) + (r0_z % $(2048))), dtype=tl.float32) * 16.0)
    r0_value = r0_value.to(tl.float32)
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
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vaddmm_ptr : RegionName := "candidate_vaddmm"
  triton {
    r1_row = tl.arange($(rows))
    r1_col = tl.arange($(cols))
    r1_lane = tl.arange($(256))
    r1_left = tl.load($(input1_ptr) + (((r1_lane[None, :] % $(256)) * $(6144)) + (r1_row[:, None] % $(6144))), dtype=tl.bfloat16)
    r1_right = tl.load($(input0_ptr) + (((r1_lane[:, None] % $(256)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.bfloat16)
    r1_value = tl.dot(r1_left, r1_right)
    r1_value = r1_value + tl.load($(candidate_vmul_ptr) + (((r1_row[:, None] % $(6144)) * $(2048)) + (r1_col[None, :] % $(2048))), dtype=tl.float32) * 1.0
    r1_value = r1_value.to(tl.float32)
    tl.store($(candidate_vaddmm_ptr) + ((r1_row[:, None] * $(cols)) + r1_col[None, :]), r1_value)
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

def candidate2 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vaddmm_ptr : RegionName := "candidate_vaddmm"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vaddmm_ptr) + ((((z / $(2048)) % $(6144)) * $(2048)) + (z % $(2048))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate2Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate2 n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_real,dot_supported]
  rfl
#axiomsClean candidate2Execution

theorem candidate_stages : candidateSource.surfaceBody =
    (candidate0 12582912).surfaceBody ++ ((candidate1 6144 2048).surfaceBody ++ ((candidate2 12582912).surfaceBody)) := by rfl
#axiomsClean candidate_stages

end
end VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def index (z : Nat) := (z/2048%6144)*2048+z%2048
theorem index_eq (i : Fin 12582912) : index i.val=i.val := by
  change (i.val/2048%6144)*2048+i.val%2048=i.val
  have hi := i.isLt
  omega

def leftValues (s : State Carrier) (rows : Nat) : Values Carrier .bf16 [rows,256] :=
  fun j => Cell.read .bf16 (s.mem "input1" (j.2.1.val%256*6144+j.1.val%6144))
def rightValues (s : State Carrier) (cols : Nat) : Values Carrier .bf16 [256,cols] :=
  fun j => Cell.read .bf16 (s.mem "input0" (j.1.val%256*2048+j.2.1.val%2048))
def dotValues (rest : Algebra Carrier) (s : State Carrier) (rows cols : Nat) : Values Carrier .fp32 [rows,cols] :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (base rest))
    .bf16 .bf16 [] (leftValues s rows) (rightValues s cols)

theorem original0_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (original0Execution rest n initial).val.mem "vmul" i.val = Cell.mk .real
      (FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" (index i.val))) (FP.Value.ofBits .fp32 0x41800000)) := by
  simp only [original0Execution]
  rw [dense_at n "vmul" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,model_load,model_mul,model_mul_explicit,id_eq,numeric,bop,
    integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex]
  simp only [show (16.0 : ℝ)=16 by norm_num,literal_sixteen,literal_sixteen_explicit]

theorem candidate0_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (candidate0Execution rest n initial).val.mem "candidate_vmul" i.val = Cell.mk .real
      (FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" (index i.val))) (FP.Value.ofBits .fp32 0x41800000)) := by
  simp only [candidate0Execution]
  rw [dense_at n "candidate_vmul" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,model_load,model_mul,model_mul_explicit,id_eq,numeric,bop,
    integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex]
  simp only [show (16.0 : ℝ)=16 by norm_num,literal_sixteen,literal_sixteen_explicit]

theorem original1_at (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) (i : Fin (rows*cols)) :
    (original1Execution rest rows cols initial).val.mem "vmm" i.val = Cell.mk .real
      (dotValues rest initial rows cols (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) := by
  simp only [original1Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "vmm" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,cast_same,cast_real,model_load,id_eq]
  rfl

theorem original2_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (original2Execution rest n initial).val.mem "vadd" i.val = Cell.mk .real
      (FP.add .ieeeValue (Cell.read .real (initial.mem "vmul" (index i.val))) (Cell.read .real (initial.mem "vmm" (index i.val)))) := by
  simp only [original2Execution]
  rw [dense_at n "vadd" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,model_load,model_add,model_add_explicit,id_eq,numeric,bop,
    integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex]

theorem original3_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (original3Execution rest n initial).val.mem "out" i.val = Cell.mk .real
      (Cell.read .real (initial.mem "vadd" (index i.val))) := by
  simp only [original3Execution]
  rw [dense_at n "out" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,model_load,id_eq,numeric,bop,
    integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex]

theorem candidate2_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (candidate2Execution rest n initial).val.mem "out" i.val = Cell.mk .real
      (Cell.read .real (initial.mem "candidate_vaddmm" (index i.val))) := by
  simp only [candidate2Execution]
  rw [dense_at n "out" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,model_load,id_eq,numeric,bop,
    integralMod,integralFloorDiv,Broadcast.leftIndex,Broadcast.rightIndex]


theorem candidate1_at (rest : Algebra Carrier) (rows cols : Nat) (initial : State Carrier) (i : Fin (rows*cols)) :
    (candidate1Execution rest rows cols initial).val.mem "candidate_vaddmm" i.val = Cell.mk .real
      (FP.add .ieeeValue (dotValues rest initial rows cols (FP.DenseTile.matrixIndex rows cols i.val i.isLt))
        (FP.mul .ieeeValue (Cell.read .real (initial.mem "candidate_vmul"
          ((i.val/cols%6144)*2048+(i.val%cols)%2048))) (FP.ScalarOpsLaws.one .fp32))) := by
  simp only [candidate1Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "candidate_vaddmm" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,cast_same,cast_real,model_load,model_mul,model_mul_explicit,model_add,model_add_explicit,model_add_explicit,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,literal_one_explicit]
  rfl
#axiomsClean candidate1_at

#axiomsClean index_eq
#axiomsClean original0_at
#axiomsClean candidate0_at
#axiomsClean original1_at
#axiomsClean original2_at
#axiomsClean original3_at
#axiomsClean candidate2_at
end
end VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

structure OriginalTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  h0 : run (model rest) (original0 12582912).surfaceBody initial = some s0
  h1 : run (model rest) (original1 6144 2048).surfaceBody s0 = some s1
  h2 : run (model rest) (original2 12582912).surfaceBody s1 = some s2
  h3 : run (model rest) (original3 12582912).surfaceBody s2 = some s3

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest 12582912 initial
  obtain ⟨s1,h1⟩ := original1Execution rest 6144 2048 s0
  obtain ⟨s2,h2⟩ := original2Execution rest 12582912 s1
  obtain ⟨s3,h3⟩ := original3Execution rest 12582912 s2
  exact ⟨s0,s1,s2,s3,h0,h1,h2,h3⟩

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : OriginalTrace rest initial) :
    run (model rest) originalSource.surfaceBody initial = some t.s3 := by
  rw [original_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  exact t.h3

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

theorem original1_frame_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original1 rows cols).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vmm" ∨ rows*cols≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original1Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest rows cols initial).property)
  rw [same]
  simp only [original1Execution]
  exact FP.DenseTile.matrix_frame rows cols "vmm" _ _ q offset' outside
#axiomsClean original1_frame_run

theorem original2_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"vadd" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest n initial).property)
  rw [same]
  simp only [original2Execution]
  exact dense_frame n "vadd" _ _ q offset' outside
#axiomsClean original2_frame_run

theorem original3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"out" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  simp only [original3Execution]
  exact dense_frame n "out" _ _ q offset' outside
#axiomsClean original3_frame_run

#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  h0 : run (model rest) (candidate0 12582912).surfaceBody initial = some s0
  h1 : run (model rest) (candidate1 6144 2048).surfaceBody s0 = some s1
  h2 : run (model rest) (candidate2 12582912).surfaceBody s1 = some s2

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution rest 12582912 initial
  obtain ⟨s1,h1⟩ := candidate1Execution rest 6144 2048 s0
  obtain ⟨s2,h2⟩ := candidate2Execution rest 12582912 s1
  exact ⟨s0,s1,s2,h0,h1,h2⟩

theorem candidate_trace_run (rest : Algebra Carrier) (initial : State Carrier) (t : CandidateTrace rest initial) :
    run (model rest) candidateSource.surfaceBody initial = some t.s2 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  exact t.h2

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
    (q : RegionName) (offset' : Nat) (outside : q≠"candidate_vaddmm" ∨ rows*cols≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate1Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest rows cols initial).property)
  rw [same]
  simp only [candidate1Execution]
  exact FP.DenseTile.matrix_frame rows cols "candidate_vaddmm" _ _ q offset' outside
#axiomsClean candidate1_frame_run

theorem candidate2_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 n).surfaceBody initial = some final)
    (q : RegionName) (offset' : Nat) (outside : q≠"out" ∨ n≤offset') :
    final.mem q offset' = initial.mem q offset' := by
  have same : final=(candidate2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest n initial).property)
  rw [same]
  simp only [candidate2Execution]
  exact dense_frame n "out" _ _ q offset' outside
#axiomsClean candidate2_frame_run

#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem original0_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original0 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vmul" i.val = Cell.mk .real
      (FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" (index i.val))) (FP.Value.ofBits .fp32 0x41800000)) := by
  have same : final=(original0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest n initial).property)
  rw [same]
  exact original0_at rest n initial i
#axiomsClean original0_at_run

theorem candidate0_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vmul" i.val = Cell.mk .real
      (FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" (index i.val))) (FP.Value.ofBits .fp32 0x41800000)) := by
  have same : final=(candidate0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest n initial).property)
  rw [same]
  exact candidate0_at rest n initial i
#axiomsClean candidate0_at_run

theorem original1_at_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original1 rows cols).surfaceBody initial = some final) (i : Fin (rows*cols)) :
    final.mem "vmm" i.val = Cell.mk .real
      (dotValues rest initial rows cols (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) := by
  have same : final=(original1Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest rows cols initial).property)
  rw [same]
  exact original1_at rest rows cols initial i
#axiomsClean original1_at_run

theorem original2_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vadd" i.val = Cell.mk .real
      (FP.add .ieeeValue (Cell.read .real (initial.mem "vmul" (index i.val))) (Cell.read .real (initial.mem "vmm" (index i.val)))) := by
  have same : final=(original2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest n initial).property)
  rw [same]
  exact original2_at rest n initial i
#axiomsClean original2_at_run

theorem original3_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "out" i.val = Cell.mk .real
      (Cell.read .real (initial.mem "vadd" (index i.val))) := by
  have same : final=(original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  exact original3_at rest n initial i
#axiomsClean original3_at_run

theorem candidate2_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "out" i.val = Cell.mk .real
      (Cell.read .real (initial.mem "candidate_vaddmm" (index i.val))) := by
  have same : final=(candidate2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest n initial).property)
  rw [same]
  exact candidate2_at rest n initial i
#axiomsClean candidate2_at_run

theorem candidate1_at_run (rest : Algebra Carrier) (rows cols : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 rows cols).surfaceBody initial = some final) (i : Fin (rows*cols)) :
    final.mem "candidate_vaddmm" i.val = Cell.mk .real
      (FP.add .ieeeValue (dotValues rest initial rows cols (FP.DenseTile.matrixIndex rows cols i.val i.isLt))
        (FP.mul .ieeeValue (Cell.read .real (initial.mem "candidate_vmul"
          ((i.val/cols%6144)*2048+(i.val%cols)%2048))) (FP.ScalarOpsLaws.one .fp32))) := by
  have same : final=(candidate1Execution rest rows cols initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest rows cols initial).property)
  rw [same]
  exact candidate1_at rest rows cols initial i
#axiomsClean candidate1_at_run

end
end VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem dot_same (rest : Algebra Carrier) (a b : State Carrier) (rows cols : Nat)
    (input0 : ∀ k, a.mem "input0" k=b.mem "input0" k)
    (input1 : ∀ k, a.mem "input1" k=b.mem "input1" k) :
    dotValues rest a rows cols=dotValues rest b rows cols := by
  unfold dotValues
  apply congrArg₂
  · funext j
    simp only [leftValues,input1]
  · funext j
    simp only [rightValues,input0]

theorem trace_dot_same (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (c : CandidateTrace rest initial) :
    dotValues rest o.s0 6144 2048=dotValues rest c.s0 6144 2048 := by
  apply dot_same
  · intro k
    rw [original0_frame_run rest 12582912 initial o.s0 o.h0 "input0" k (Or.inl (by decide)),
      candidate0_frame_run rest 12582912 initial c.s0 c.h0 "input0" k (Or.inl (by decide))]
  · intro k
    rw [original0_frame_run rest 12582912 initial o.s0 o.h0 "input1" k (Or.inl (by decide)),
      candidate0_frame_run rest 12582912 initial c.s0 c.h0 "input1" k (Or.inl (by decide))]

theorem original_output (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (i : Fin 12582912) :
    o.s3.mem "out" i.val=Cell.mk .real
      (FP.add .ieeeValue
        (FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" i.val)) (FP.Value.ofBits .fp32 0x41800000))
        (dotValues rest o.s0 6144 2048 (FP.DenseTile.matrixIndex 6144 2048 i.val i.isLt))) := by
  rw [original3_at_run rest 12582912 o.s2 o.s3 o.h3 i,index_eq,
    original2_at_run rest 12582912 o.s1 o.s2 o.h2 i,index_eq]
  simp only [Cell.read_same]
  rw [original1_frame_run rest 6144 2048 o.s0 o.s1 o.h1 "vmul" i.val (Or.inl (by decide)),
    original0_at_run rest 12582912 initial o.s0 o.h0 i,index_eq,
    original1_at_run rest 6144 2048 o.s0 o.s1 o.h1 i]
  simp only [Cell.read_same]

theorem candidate_output (rest : Algebra Carrier) (initial : State Carrier)
    (c : CandidateTrace rest initial) (i : Fin 12582912) :
    c.s2.mem "out" i.val=Cell.mk .real
      (FP.add .ieeeValue
        (dotValues rest c.s0 6144 2048 (FP.DenseTile.matrixIndex 6144 2048 i.val i.isLt))
        (FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" i.val)) (FP.Value.ofBits .fp32 0x41800000))) := by
  rw [candidate2_at_run rest 12582912 c.s1 c.s2 c.h2 i,index_eq,
    candidate1_at_run rest 6144 2048 c.s0 c.s1 c.h1 i]
  simp only [Cell.read_same,Nat.mod_mod]
  change Cell.mk .real (FP.add .ieeeValue _ (FP.mul .ieeeValue
    (Cell.read .real (c.s0.mem "candidate_vmul" (index i.val))) (FP.ScalarOpsLaws.one .fp32))) = _
  rw [index_eq,candidate0_at_run rest 12582912 initial c.s0 c.h0 i,index_eq]
  simp only [Cell.read_same,VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph.WordResults.mul_result_one]

theorem outputs_equal (rest : Algebra Carrier) (initial : State Carrier)
    (o : OriginalTrace rest initial) (c : CandidateTrace rest initial) (i : Fin 12582912) :
    o.s3.mem "out" i.val=c.s2.mem "out" i.val := by
  rw [original_output rest initial o i,candidate_output rest initial c i,trace_dot_same rest initial o c]
  exact congrArg (Cell.mk .real) (FP.ScalarOpsLaws.add_comm .ieeeValue _ _)

#axiomsClean dot_same
#axiomsClean trace_dot_same
#axiomsClean original_output
#axiomsClean candidate_output
#axiomsClean outputs_equal
end
end VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original0_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 12582912≤bounds "parameter0")
    (hw : n≤bounds "vmul") (initial : State Carrier) :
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
    have addressBound : ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)) < bounds "parameter0" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original1_safe (rest : Algebra Carrier) (rows cols : Nat)
    (bounds : RegionName → Nat) (hr0 : 1572864≤bounds "input1") (hr1 : 524288≤bounds "input0")
    (hw : rows*cols≤bounds "vmm") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original1 rows cols).surfaceBody initial := by
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    have addressBound : (((k.val % 256) * 6144) + (i.val % 6144)) < bounds "input1" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 256) * 2048) + (k.val % 2048)) < bounds "input0" := by omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem original2_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 12582912≤bounds "vmul") (hr1 : 12582912≤bounds "vmm")
    (hw : n≤bounds "vadd") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original2 n).surfaceBody initial := by
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)) < bounds "vmul" := by omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)) < bounds "vmm" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original3_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 12582912≤bounds "vadd")
    (hw : n≤bounds "out") (initial : State Carrier) :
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
    have addressBound : ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)) < bounds "vadd" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem candidate0_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 12582912≤bounds "parameter0")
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
    have addressBound : ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)) < bounds "parameter0" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem candidate1_safe (rest : Algebra Carrier) (rows cols : Nat)
    (bounds : RegionName → Nat) (hr0 : 1572864≤bounds "input1") (hr1 : 524288≤bounds "input0") (hr2 : 12582912≤bounds "candidate_vmul")
    (hw : rows*cols≤bounds "candidate_vaddmm") (initial : State Carrier) :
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
    have addressBound : (((k.val % 256) * 6144) + (i.val % 6144)) < bounds "input1" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 256) * 2048) + (k.val % 2048)) < bounds "input0" := by omega
    simpa using addressBound
  · intro i k
    have addressBound : (((i.val % 6144) * 2048) + (k.val % 2048)) < bounds "candidate_vmul" := by omega
    simpa using addressBound
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem candidate2_safe (rest : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hr0 : 12582912≤bounds "candidate_vaddmm")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate2 n).surfaceBody initial := by
  simp [candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_real,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    have addressBound : ((((i.val / 2048) % 6144) * 2048) + (i.val % 2048)) < bounds "candidate_vaddmm" := by omega
    simpa using addressBound
  · intro i
    exact i.isLt.trans_le hw

theorem original_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (h0 : 12582912≤bounds "parameter0")
    (h1 : 524288≤bounds "input0")
    (h2 : 1572864≤bounds "input1")
    (h3 : 12582912≤bounds "vmul")
    (h4 : 12582912≤bounds "vmm")
    (h5 : 12582912≤bounds "vadd")
    (h6 : 12582912≤bounds "out")
    (initial : State Carrier) (t : OriginalTrace rest initial) :
    Safety.traceSafeList (model rest) bounds originalSource.surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe rest 12582912 bounds h0 h3 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe rest 6144 2048 bounds h2 h1 h4 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe rest 12582912 bounds h3 h4 h5 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  exact original3_safe rest 12582912 bounds h5 h6 t.s2

theorem candidate_trace_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (h0 : 12582912≤bounds "parameter0")
    (h1 : 524288≤bounds "input0")
    (h2 : 1572864≤bounds "input1")
    (h3 : 12582912≤bounds "candidate_vmul")
    (h4 : 12582912≤bounds "candidate_vaddmm")
    (h5 : 12582912≤bounds "out")
    (initial : State Carrier) (t : CandidateTrace rest initial) :
    Safety.traceSafeList (model rest) bounds candidateSource.surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe rest 12582912 bounds h0 h3 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe rest 6144 2048 bounds h2 h1 h3 h4 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  exact candidate2_safe rest 12582912 bounds h4 h5 t.s1

#axiomsClean original0_safe

#axiomsClean original1_safe

#axiomsClean original2_safe

#axiomsClean original3_safe

#axiomsClean original_trace_safe

#axiomsClean candidate0_safe

#axiomsClean candidate1_safe

#axiomsClean candidate2_safe

#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_accum_wgrad.SourceGraph
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

abbrev io := VeriTile.Bench.PretrainKernels.local_wgrad_accum.IO.FP.io Carrier
abbrev admissible := @VeriTile.Bench.PretrainKernels.local_wgrad_accum.IO.FP.admissible Carrier

def source (candidate : Bool) : ComputeKernel :=
  if candidate then candidateSource else originalSource

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : io.Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram io (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.fp32]

theorem original_trace_frame (rest : Algebra Carrier) (initial : State Carrier)
    (t : OriginalTrace rest initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"vmul" ∨ 12582912≤offset)
    (h1 : q≠"vmm" ∨ 12582912≤offset)
    (h2 : q≠"vadd" ∨ 12582912≤offset)
    (h3 : q≠"out" ∨ 12582912≤offset)
    : t.s3.mem q offset=initial.mem q offset := by
  rw [original3_frame_run rest 12582912 t.s2 t.s3 t.h3 q offset h3]
  rw [original2_frame_run rest 12582912 t.s1 t.s2 t.h2 q offset h2]
  rw [original1_frame_run rest 6144 2048 t.s0 t.s1 t.h1 q offset h1]
  rw [original0_frame_run rest 12582912 initial t.s0 t.h0 q offset h0]
#axiomsClean original_trace_frame

theorem candidate_trace_frame (rest : Algebra Carrier) (initial : State Carrier)
    (t : CandidateTrace rest initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"candidate_vmul" ∨ 12582912≤offset)
    (h1 : q≠"candidate_vaddmm" ∨ 12582912≤offset)
    (h2 : q≠"out" ∨ 12582912≤offset)
    : t.s2.mem q offset=initial.mem q offset := by
  rw [candidate2_frame_run rest 12582912 t.s1 t.s2 t.h2 q offset h2]
  rw [candidate1_frame_run rest 6144 2048 t.s0 t.s1 t.h1 q offset h1]
  rw [candidate0_frame_run rest 12582912 initial t.s0 t.h0 q offset h0]
#axiomsClean candidate_trace_frame

theorem equivalent (rest : Algebra Carrier)
    (allowed : io.Inputs → Prop) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false allowed domain ≡[R] pipeline rest Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds boundedIO initial _
  change io.InBounds bounds vals at boundedIO
  have hparameter0 : 12582912≤bounds "parameter0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "parameter0" :=
      boundedIO.2.1 (0 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hinput0 : 524288≤bounds "input0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "input0" :=
      boundedIO.2.1 (1 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hinput1 : 1572864≤bounds "input1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [1572864] (i,PUnit.unit) < bounds "input1" :=
      boundedIO.2.1 (2 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hout : 12582912≤bounds "out" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "out" :=
      boundedIO.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmul : 12582912≤bounds "vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "vmul" :=
      boundedIO.2.2.2 (0 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvmm : 12582912≤bounds "vmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "vmm" :=
      boundedIO.2.2.2 (1 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hvadd : 12582912≤bounds "vadd" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "vadd" :=
      boundedIO.2.2.2 (2 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vmul : 12582912≤bounds "candidate_vmul" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "candidate_vmul" :=
      boundedIO.2.2.2 (3 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  have hcandidate_vaddmm : 12582912≤bounds "candidate_vaddmm" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [12582912] (i,PUnit.unit) < bounds "candidate_vaddmm" :=
      boundedIO.2.2.2 (4 : Fin 5) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial initial
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest seed) := ⟨originalTrace rest seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest seed) := ⟨candidateTrace rest seed⟩
  refine ⟨?_,?_,left.s3,right.s2,?_,?_,?_,?_,?_⟩
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact original_trace_safe rest bounds hparameter0 hinput0 hinput1 hvmul hvmm hvadd hout seed left
  · simp [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,scheduleSafe_singleton,Invocation.Safe,TraceSafe,source]
    exact candidate_trace_safe rest bounds hparameter0 hinput0 hinput1 hcandidate_vmul hcandidate_vaddmm hout seed right
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      original_trace_run rest seed left
  · simpa [pipeline,ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO,source,runSchedule_singleton,Invocation.run,FP.Structural.exec] using
      candidate_trace_run rest seed right
  · intro o j _
    have only : o=(0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s3.mem "out" (TileShape.linearIndex [12582912] j)) =
      mapCell id (right.s2.mem "out" (TileShape.linearIndex [12582912] j))
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using
      congrArg (mapCell id) (outputs_equal rest seed left right j.1)
  · intro q offset outside
    change io.Outside vals q offset at outside
    have ovmul := outside_of_lanes (n := 12582912) q "vmul" offset fun i => by
      have h : q≠"vmul" ∨ offset≠TileShape.linearIndex [12582912] (i,PUnit.unit) :=
        outside.2 (0 : Fin 5) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovmm := outside_of_lanes (n := 12582912) q "vmm" offset fun i => by
      have h : q≠"vmm" ∨ offset≠TileShape.linearIndex [12582912] (i,PUnit.unit) :=
        outside.2 (1 : Fin 5) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ovadd := outside_of_lanes (n := 12582912) q "vadd" offset fun i => by
      have h : q≠"vadd" ∨ offset≠TileShape.linearIndex [12582912] (i,PUnit.unit) :=
        outside.2 (2 : Fin 5) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 12582912) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [12582912] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      original_trace_frame rest seed left q offset ovmul ovmm ovadd oout
  · intro q offset outside
    change io.Outside vals q offset at outside
    have ocandidate_vmul := outside_of_lanes (n := 12582912) q "candidate_vmul" offset fun i => by
      have h : q≠"candidate_vmul" ∨ offset≠TileShape.linearIndex [12582912] (i,PUnit.unit) :=
        outside.2 (3 : Fin 5) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have ocandidate_vaddmm := outside_of_lanes (n := 12582912) q "candidate_vaddmm" offset fun i => by
      have h : q≠"candidate_vaddmm" ∨ offset≠TileShape.linearIndex [12582912] (i,PUnit.unit) :=
        outside.2 (4 : Fin 5) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    have oout := outside_of_lanes (n := 12582912) q "out" offset fun i => by
      have h : q≠"out" ∨ offset≠TileShape.linearIndex [12582912] (i,PUnit.unit) :=
        outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using h
    simpa only [seed,Invocation.initial_mem] using
      candidate_trace_frame rest seed right q offset ocandidate_vmul ocandidate_vaddmm oout

#axiomsClean equivalent
end
end VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph
