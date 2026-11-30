import bench.pretrain_kernels.tasks.local_muon_syrk_gram.Proofs.FP.Graph
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Carrier := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.Carrier
abbrev value16 := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.value16
abbrev value32 := VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.value32
def scale32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3ca3d70a
def scale16 : FP.Value .bf16 := FP.Value.ofBits .bf16 0x3ca4
noncomputable def supplied (rest : Algebra Carrier) : Algebra Carrier :=
  {rest with literal := fun p d x => if x=(1/50 : ℝ) then value32 scale32 else rest.literal p d x}
abbrev word (rest : Algebra Carrier) :=
  VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word (supplied rest)
abbrev model (rest : Algebra Carrier) :=
  VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model (supplied rest)

theorem scale_round : FP.round .fp32 .ieeeValue (1/50 : Rat) Bool.false=scale32 := by decide +kernel
theorem scale_cast : FP.cast .bf16 .ieeeValue scale32=scale16 := by decide +kernel
theorem model_load (rest : Algebra Carrier) (a : Carrier) : (model rest).fp32Load a=a := rfl
theorem cast_same (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) (a : Carrier) :
    (model rest).cast p d d a=a :=
  VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.cast_same (supplied rest) p d a
theorem cast_real (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .fp32 .real a=a := rfl
theorem cast_real32 (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .real .fp32 a=a := rfl
theorem cast_narrow (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .fp32 .bf16 a=value16 (FP.cast .bf16 .ieeeValue a.2) := rfl
theorem cast_narrow_real (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .real .bf16 a=value16 (FP.cast .bf16 .ieeeValue a.2) := rfl
theorem cast_widen (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .bf16 .fp32 a=value32 (FP.cast .fp32 .ieeeValue a.1) := rfl
theorem literal_one (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 1=value32 (FP.ScalarOpsLaws.one .fp32) :=
  VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.literal_one (supplied rest) p
theorem literal_scale (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real (1/50)=value32 scale32 := by
  norm_num [model,VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.word,supplied,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    show FloatDType.real≠.bf16 by decide]
theorem model_mul16 (rest : Algebra Carrier) (p : Option ComputeDType) (a b : Carrier) :
    (model rest).binary p .bf16 .mul a b=value16 (FP.mul .ieeeValue a.1 b.1) := rfl
theorem model_mul32 (rest : Algebra Carrier) (p : Option ComputeDType) (a b : Carrier) :
    (model rest).binary p .fp32 .mul a b=value32 (FP.mul .ieeeValue a.2 b.2) := rfl
theorem model_add32 (rest : Algebra Carrier) (p : Option ComputeDType) (a b : Carrier) :
    (model rest).binary p .fp32 .add a b=value32 (FP.add .ieeeValue a.2 b.2) := rfl
theorem widen_one (x : FP.Value .bf16) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue x) (FP.ScalarOpsLaws.one .fp32)=
      FP.cast .fp32 .ieeeValue x :=
  VeriTile.Bench.PretrainKernels.local_wgrad_accum.SourceGraph.WordResults.mul_cast_one .fp32 x

theorem value32_snd (a : FP.Value .fp32) : (value32 a).2=a := rfl
theorem value16_fst (a : FP.Value .bf16) : (value16 a).1=a := rfl
theorem cast_widen_real (rest : Algebra Carrier) (p : Option ComputeDType) (a : Carrier) :
    (model rest).cast p .bf16 .real a=value32 (FP.cast .fp32 .ieeeValue a.1) := rfl
theorem model_mul_real (rest : Algebra Carrier) (p : Option ComputeDType) (a b : Carrier) :
    (model rest).binary p .real .mul a b=value32 (FP.mul .ieeeValue a.2 b.2) := rfl
theorem model_add_real (rest : Algebra Carrier) (p : Option ComputeDType) (a b : Carrier) :
    (model rest).binary p .real .add a b=value32 (FP.add .ieeeValue a.2 b.2) := rfl

theorem dot_supported (rest : Algebra Carrier) (p : Option ComputeDType) {m k n : Nat}
    (a : Values Carrier .bf16 [m,k]) (b : Values Carrier .bf16 [k,n]) :
    (model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) a b =
      some (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
        (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (word rest))
        .bf16 .bf16 [] a b) :=
  VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.dot_supported (supplied rest) p a b

#axiomsClean scale_round
#axiomsClean scale_cast
#axiomsClean literal_scale
#axiomsClean widen_one
#axiomsClean dot_supported
end
end VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph

namespace VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def originalSource (rows cols width : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let parameter1_ptr : RegionName := "parameter1"
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vaddmm_ptr : RegionName := "vaddmm"
  triton {
    r0_z = tl.arange($(cols*width))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(width)) % $(cols)) * $(width)) + (r0_z % $(width))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(cols*width)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(cols))
    r1_value = (tl.load($(parameter1_ptr) + r1_z, dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(cols)])
    tl.store($(vmul_1_ptr) + r1_z, r1_value)
    r2_row = tl.arange($(rows))
    r2_col = tl.arange($(cols))
    r2_lane = tl.arange($(width))
    r2_left = tl.load($(input0_ptr) + (((r2_row[:, None] % $(rows)) * $(width)) + (r2_lane[None, :] % $(width))), dtype=tl.bfloat16)
    r2_right = tl.load($(vmul_ptr) + (((r2_col[None, :] % $(cols)) * $(width)) + (r2_lane[:, None] % $(width))), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value + tl.cast(tl.load($(vmul_1_ptr) + (r2_col[None, :] % $(cols)), dtype=tl.bfloat16), tl.float32) * 1.0
    r2_value = r2_value.to(tl.bfloat16)
    tl.store($(vaddmm_ptr) + ((r2_row[:, None] * $(cols)) + r2_col[None, :]), r2_value)
    z = tl.arange($(rows*cols))
    value = tl.load($(vaddmm_ptr) + ((((z / $(cols)) % $(rows)) * $(cols)) + (z % $(cols))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows*cols)])
    tl.store($(out_ptr) + z, value)
  }

def original0 (rows cols width n : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r0_z = tl.arange($(n))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(width)) % $(cols)) * $(width)) + (r0_z % $(width))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
  }

def original0Execution (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original0 rows cols width n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original0Execution

def original1 (rows cols width n : Nat) : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r1_z = tl.arange($(n))
    r1_value = (tl.load($(parameter1_ptr) + r1_z, dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vmul_1_ptr) + r1_z, r1_value)
  }

def original1Execution (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original1 rows cols width n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original1Execution

def original2 (rows cols width : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vmul_ptr : RegionName := "vmul"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vaddmm_ptr : RegionName := "vaddmm"
  triton {
    r2_row = tl.arange($(rows))
    r2_col = tl.arange($(cols))
    r2_lane = tl.arange($(width))
    r2_left = tl.load($(input0_ptr) + (((r2_row[:, None] % $(rows)) * $(width)) + (r2_lane[None, :] % $(width))), dtype=tl.bfloat16)
    r2_right = tl.load($(vmul_ptr) + (((r2_col[None, :] % $(cols)) * $(width)) + (r2_lane[:, None] % $(width))), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value + tl.cast(tl.load($(vmul_1_ptr) + (r2_col[None, :] % $(cols)), dtype=tl.bfloat16), tl.float32) * 1.0
    r2_value = r2_value.to(tl.bfloat16)
    tl.store($(vaddmm_ptr) + ((r2_row[:, None] * $(cols)) + r2_col[None, :]), r2_value)
  }

def original2Execution (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original2 rows cols width).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original2Execution

def original3 (rows cols width n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vaddmm_ptr : RegionName := "vaddmm"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vaddmm_ptr) + ((((z / $(cols)) % $(rows)) * $(cols)) + (z % $(cols))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def original3Execution (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original3 rows cols width n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean original3Execution

theorem original_stages (rows cols width : Nat) : (originalSource rows cols width).surfaceBody =
    (original0 (rows) (cols) (width) (cols*width)).surfaceBody ++ ((original1 (rows) (cols) (width) (cols)).surfaceBody ++ ((original2 (rows) (cols) (width)).surfaceBody ++ ((original3 (rows) (cols) (width) (rows*cols)).surfaceBody))) := by rfl
#axiomsClean original_stages

def candidateSource (rows cols width : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let parameter1_ptr : RegionName := "parameter1"
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let vmul_1_ptr : RegionName := "vmul_1"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r0_z = tl.arange($(cols*width))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(width)) % $(cols)) * $(width)) + (r0_z % $(width))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(cols*width)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(cols))
    r1_value = (tl.load($(parameter1_ptr) + r1_z, dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(cols)])
    tl.store($(candidate_vmul_1_ptr) + r1_z, r1_value)
    r2_row = tl.arange($(rows))
    r2_col = tl.arange($(cols))
    r2_lane = tl.arange($(width))
    r2_left = tl.load($(input0_ptr) + (((r2_row[:, None] % $(rows)) * $(width)) + (r2_lane[None, :] % $(width))), dtype=tl.bfloat16)
    r2_right = tl.load($(candidate_vmul_ptr) + (((r2_col[None, :] % $(cols)) * $(width)) + (r2_lane[:, None] % $(width))), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.float32)
    tl.store($(candidate_vmm_ptr) + ((r2_row[:, None] * $(cols)) + r2_col[None, :]), r2_value)
    r3_z = tl.arange($(cols))
    r3_value = tl.load($(candidate_vmul_1_ptr) + r3_z, dtype=tl.bfloat16)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(cols)])
    tl.store($(candidate_vto_copy_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(rows*cols))
    r4_value = (tl.load($(candidate_vmm_ptr) + ((((r4_z / $(cols)) % $(rows)) * $(cols)) + (r4_z % $(cols))), dtype=tl.float32) + tl.load($(candidate_vto_copy_ptr) + (r4_z % $(cols)), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(rows*cols)])
    tl.store($(candidate_vadd_ptr) + r4_z, r4_value)
    r5_z = tl.arange($(rows*cols))
    r5_value = tl.load($(candidate_vadd_ptr) + ((((r5_z / $(cols)) % $(rows)) * $(cols)) + (r5_z % $(cols))), dtype=tl.float32)
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(rows*cols)])
    tl.store($(candidate_vto_copy_1_ptr) + r5_z, r5_value)
    z = tl.arange($(rows*cols))
    value = tl.load($(candidate_vto_copy_1_ptr) + ((((z / $(cols)) % $(rows)) * $(cols)) + (z % $(cols))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows*cols)])
    tl.store($(out_ptr) + z, value)
  }

def candidate0 (rows cols width n : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(n))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(width)) % $(cols)) * $(width)) + (r0_z % $(width))), dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
  }

def candidate0Execution (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate0 rows cols width n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate0Execution

def candidate1 (rows cols width n : Nat) : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r1_z = tl.arange($(n))
    r1_value = (tl.load($(parameter1_ptr) + r1_z, dtype=tl.bfloat16) * tl.cast(0.02, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(candidate_vmul_1_ptr) + r1_z, r1_value)
  }

def candidate1Execution (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate1 rows cols width n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate1Execution

def candidate2 (rows cols width : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r2_row = tl.arange($(rows))
    r2_col = tl.arange($(cols))
    r2_lane = tl.arange($(width))
    r2_left = tl.load($(input0_ptr) + (((r2_row[:, None] % $(rows)) * $(width)) + (r2_lane[None, :] % $(width))), dtype=tl.bfloat16)
    r2_right = tl.load($(candidate_vmul_ptr) + (((r2_col[None, :] % $(cols)) * $(width)) + (r2_lane[:, None] % $(width))), dtype=tl.bfloat16)
    r2_value = tl.dot(r2_left, r2_right)
    r2_value = r2_value.to(tl.float32)
    tl.store($(candidate_vmm_ptr) + ((r2_row[:, None] * $(cols)) + r2_col[None, :]), r2_value)
  }

def candidate2Execution (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate2 rows cols width).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate2Execution

def candidate3 (rows cols width n : Nat) : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.load($(candidate_vmul_1_ptr) + r3_z, dtype=tl.bfloat16)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(candidate_vto_copy_ptr) + r3_z, r3_value)
  }

def candidate3Execution (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate3 rows cols width n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate3Execution

def candidate4 (rows cols width n : Nat) : ComputeKernel :=
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r4_z = tl.arange($(n))
    r4_value = (tl.load($(candidate_vmm_ptr) + ((((r4_z / $(cols)) % $(rows)) * $(cols)) + (r4_z % $(cols))), dtype=tl.float32) + tl.load($(candidate_vto_copy_ptr) + (r4_z % $(cols)), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(candidate_vadd_ptr) + r4_z, r4_value)
  }

def candidate4Execution (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate4 rows cols width n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate4Execution

def candidate5 (rows cols width n : Nat) : ComputeKernel :=
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.load($(candidate_vadd_ptr) + ((((r5_z / $(cols)) % $(rows)) * $(cols)) + (r5_z % $(cols))), dtype=tl.float32)
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(candidate_vto_copy_1_ptr) + r5_z, r5_value)
  }

def candidate5Execution (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate5 rows cols width n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate5Execution

def candidate6 (rows cols width n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vto_copy_1_ptr) + ((((z / $(cols)) % $(rows)) * $(cols)) + (z % $(cols))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate6Execution (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate6 rows cols width n).surfaceBody initial = some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,dot_supported]
  rfl
#axiomsClean candidate6Execution

theorem candidate_stages (rows cols width : Nat) : (candidateSource rows cols width).surfaceBody =
    (candidate0 (rows) (cols) (width) (cols*width)).surfaceBody ++ ((candidate1 (rows) (cols) (width) (cols)).surfaceBody ++ ((candidate2 (rows) (cols) (width)).surfaceBody ++ ((candidate3 (rows) (cols) (width) (cols)).surfaceBody ++ ((candidate4 (rows) (cols) (width) (rows*cols)).surfaceBody ++ ((candidate5 (rows) (cols) (width) (rows*cols)).surfaceBody ++ ((candidate6 (rows) (cols) (width) (rows*cols)).surfaceBody)))))) := by rfl
#axiomsClean candidate_stages

end
end VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph

namespace VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def index (rows cols z : Nat) := (z/cols%rows)*cols+z%cols
theorem index_eq (rows cols : Nat) (pc : 0<cols) (i : Fin (rows*cols)) :
    index rows cols i.val=i.val := by
  have hdiv : i.val/cols<rows := (Nat.div_lt_iff_lt_mul pc).2 i.isLt
  simp only [index,Nat.mod_eq_of_lt hdiv]
  simpa only [Nat.mul_comm] using Nat.div_add_mod i.val cols

def leftValues (s : State Carrier) (rows width : Nat) : Values Carrier .bf16 [rows,width] :=
  fun j => Cell.read .bf16 (s.mem "input0" (j.1.val%rows*width+j.2.1.val%width))
def rightValues (s : State Carrier) (q : RegionName) (cols width : Nat) : Values Carrier .bf16 [width,cols] :=
  fun j => Cell.read .bf16 (s.mem q (j.2.1.val%cols*width+j.1.val%width))
def dotValues (rest : Algebra Carrier) (s : State Carrier) (q : RegionName) (rows cols width : Nat) : Values Carrier .fp32 [rows,cols] :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar (word rest))
    .bf16 .bf16 [] (leftValues s rows width) (rightValues s q cols width)

def narrow (a : Carrier) := value16 (FP.cast .bf16 .ieeeValue a.2)
def widen (a : Carrier) := value32 (FP.cast .fp32 .ieeeValue a.1)
def mul16 (a b : Carrier) := value16 (FP.mul .ieeeValue a.1 b.1)
def mul32 (a b : Carrier) := value32 (FP.mul .ieeeValue a.2 b.2)
def add32 (a b : Carrier) := value32 (FP.add .ieeeValue a.2 b.2)

theorem original0_at (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) (i : Fin (n)) :
    (original0Execution rest rows cols width n initial).val.mem "vmul" i.val = Cell.mk .bf16 (mul16 (Cell.read .bf16 (initial.mem "parameter0" (index cols width i.val))) (value16 scale16)) := by
  simp only [original0Execution]
  rw [dense_at n "vmul" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean original0_at

theorem original1_at (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) (i : Fin (n)) :
    (original1Execution rest rows cols width n initial).val.mem "vmul_1" i.val = Cell.mk .bf16 (mul16 (Cell.read .bf16 (initial.mem "parameter1" (i.val))) (value16 scale16)) := by
  simp only [original1Execution]
  rw [dense_at n "vmul_1" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean original1_at

theorem original2_at (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) (i : Fin (rows*cols)) :
    (original2Execution rest rows cols width initial).val.mem "vaddmm" i.val = Cell.mk .bf16 (narrow (add32 (dotValues rest initial "vmul" rows cols width (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) (mul32 (widen (Cell.read .bf16 (initial.mem "vmul_1" ((i.val%cols)%cols)))) (value32 (FP.ScalarOpsLaws.one .fp32))))) := by
  simp only [original2Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "vaddmm" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean original2_at

theorem original3_at (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) (i : Fin (n)) :
    (original3Execution rest rows cols width n initial).val.mem "out" i.val = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vaddmm" (index rows cols i.val)))) := by
  simp only [original3Execution]
  rw [dense_at n "out" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean original3_at

theorem candidate0_at (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) (i : Fin (n)) :
    (candidate0Execution rest rows cols width n initial).val.mem "candidate_vmul" i.val = Cell.mk .bf16 (mul16 (Cell.read .bf16 (initial.mem "parameter0" (index cols width i.val))) (value16 scale16)) := by
  simp only [candidate0Execution]
  rw [dense_at n "candidate_vmul" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean candidate0_at

theorem candidate1_at (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) (i : Fin (n)) :
    (candidate1Execution rest rows cols width n initial).val.mem "candidate_vmul_1" i.val = Cell.mk .bf16 (mul16 (Cell.read .bf16 (initial.mem "parameter1" (i.val))) (value16 scale16)) := by
  simp only [candidate1Execution]
  rw [dense_at n "candidate_vmul_1" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean candidate1_at

theorem candidate2_at (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) (i : Fin (rows*cols)) :
    (candidate2Execution rest rows cols width initial).val.mem "candidate_vmm" i.val = Cell.mk .real ((dotValues rest initial "candidate_vmul" rows cols width (FP.DenseTile.matrixIndex rows cols i.val i.isLt))) := by
  simp only [candidate2Execution]
  rw [FP.DenseTile.matrix_at_explicit rows cols "candidate_vmm" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean candidate2_at

theorem candidate3_at (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) (i : Fin (n)) :
    (candidate3Execution rest rows cols width n initial).val.mem "candidate_vto_copy" i.val = Cell.mk .real (widen (Cell.read .bf16 (initial.mem "candidate_vmul_1" (i.val)))) := by
  simp only [candidate3Execution]
  rw [dense_at n "candidate_vto_copy" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean candidate3_at

theorem candidate4_at (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) (i : Fin (n)) :
    (candidate4Execution rest rows cols width n initial).val.mem "candidate_vadd" i.val = Cell.mk .real (add32 (Cell.read .real (initial.mem "candidate_vmm" (index rows cols i.val))) (Cell.read .real (initial.mem "candidate_vto_copy" (i.val%cols)))) := by
  simp only [candidate4Execution]
  rw [dense_at n "candidate_vadd" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean candidate4_at

theorem candidate5_at (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) (i : Fin (n)) :
    (candidate5Execution rest rows cols width n initial).val.mem "candidate_vto_copy_1" i.val = Cell.mk .bf16 (narrow (Cell.read .real (initial.mem "candidate_vadd" (index rows cols i.val)))) := by
  simp only [candidate5Execution]
  rw [dense_at n "candidate_vto_copy_1" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean candidate5_at

theorem candidate6_at (rest : Algebra Carrier) (rows cols width n : Nat) (initial : State Carrier) (i : Fin (n)) :
    (candidate6Execution rest rows cols width n initial).val.mem "out" i.val = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vto_copy_1" (index rows cols i.val)))) := by
  simp only [candidate6Execution]
  rw [dense_at n "out" _ _ i.val i.isLt]
  simp only [index,ofFloat,toFloat,cast_same,cast_real,cast_real32,cast_narrow,cast_narrow_real,cast_widen,
    model_mul_real,model_add_real,cast_widen_real,model_load,model_mul16,model_mul32,model_add32,literal_one,
    id_eq,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv]
  try simp only [show (0.02 : ℝ)=(1/50) by norm_num,literal_scale,cast_narrow_real,value32_snd,scale_cast]
  try simp only [show (1.0 : ℝ)=1 by norm_num,literal_one,value32_snd]
  try simp only [narrow,widen,mul16,mul32,add32,value32_snd,value16_fst,scale_cast]
  try rfl
#axiomsClean candidate6_at

#axiomsClean index_eq
end
end VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph

namespace VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

structure OriginalTrace (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  h0 : run (model rest) (original0 (rows) (cols) (width) (cols*width)).surfaceBody initial = some s0
  h1 : run (model rest) (original1 (rows) (cols) (width) (cols)).surfaceBody s0 = some s1
  h2 : run (model rest) (original2 (rows) (cols) (width)).surfaceBody s1 = some s2
  h3 : run (model rest) (original3 (rows) (cols) (width) (rows*cols)).surfaceBody s2 = some s3

def originalTrace (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) : OriginalTrace rest rows cols width initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest (rows) (cols) (width) (cols*width) initial
  obtain ⟨s1,h1⟩ := original1Execution rest (rows) (cols) (width) (cols) s0
  obtain ⟨s2,h2⟩ := original2Execution rest (rows) (cols) (width) s1
  obtain ⟨s3,h3⟩ := original3Execution rest (rows) (cols) (width) (rows*cols) s2
  exact ⟨s0,s1,s2,s3,h0,h1,h2,h3⟩

theorem original_trace_run (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) (t : OriginalTrace rest rows cols width initial) :
    run (model rest) (originalSource rows cols width).surfaceBody initial = some t.s3 := by
  rw [original_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  exact t.h3

theorem original0_frame_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original0 rows cols width n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vmul" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(original0Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest rows cols width n initial).property)
  rw [same]
  simp only [original0Execution]
  exact dense_frame n "vmul" _ _ q offset outside
#axiomsClean original0_frame_run

theorem original1_frame_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original1 rows cols width n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vmul_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(original1Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest rows cols width n initial).property)
  rw [same]
  simp only [original1Execution]
  exact dense_frame n "vmul_1" _ _ q offset outside
#axiomsClean original1_frame_run

theorem original2_frame_run (rest : Algebra Carrier) (rows cols width : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 rows cols width).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vaddmm" ∨ rows*cols≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(original2Execution rest rows cols width initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest rows cols width initial).property)
  rw [same]
  simp only [original2Execution]
  exact FP.DenseTile.matrix_frame rows cols "vaddmm" _ _ q offset outside
#axiomsClean original2_frame_run

theorem original3_frame_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 rows cols width n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(original3Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest rows cols width n initial).property)
  rw [same]
  simp only [original3Execution]
  exact dense_frame n "out" _ _ q offset outside
#axiomsClean original3_frame_run

#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  s5 : State Carrier
  s6 : State Carrier
  h0 : run (model rest) (candidate0 (rows) (cols) (width) (cols*width)).surfaceBody initial = some s0
  h1 : run (model rest) (candidate1 (rows) (cols) (width) (cols)).surfaceBody s0 = some s1
  h2 : run (model rest) (candidate2 (rows) (cols) (width)).surfaceBody s1 = some s2
  h3 : run (model rest) (candidate3 (rows) (cols) (width) (cols)).surfaceBody s2 = some s3
  h4 : run (model rest) (candidate4 (rows) (cols) (width) (rows*cols)).surfaceBody s3 = some s4
  h5 : run (model rest) (candidate5 (rows) (cols) (width) (rows*cols)).surfaceBody s4 = some s5
  h6 : run (model rest) (candidate6 (rows) (cols) (width) (rows*cols)).surfaceBody s5 = some s6

def candidateTrace (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) : CandidateTrace rest rows cols width initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution rest (rows) (cols) (width) (cols*width) initial
  obtain ⟨s1,h1⟩ := candidate1Execution rest (rows) (cols) (width) (cols) s0
  obtain ⟨s2,h2⟩ := candidate2Execution rest (rows) (cols) (width) s1
  obtain ⟨s3,h3⟩ := candidate3Execution rest (rows) (cols) (width) (cols) s2
  obtain ⟨s4,h4⟩ := candidate4Execution rest (rows) (cols) (width) (rows*cols) s3
  obtain ⟨s5,h5⟩ := candidate5Execution rest (rows) (cols) (width) (rows*cols) s4
  obtain ⟨s6,h6⟩ := candidate6Execution rest (rows) (cols) (width) (rows*cols) s5
  exact ⟨s0,s1,s2,s3,s4,s5,s6,h0,h1,h2,h3,h4,h5,h6⟩

theorem candidate_trace_run (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier) (t : CandidateTrace rest rows cols width initial) :
    run (model rest) (candidateSource rows cols width).surfaceBody initial = some t.s6 := by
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
  rw [run_append,t.h5]
  simp only [Option.bind_some]
  exact t.h6

theorem candidate0_frame_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 rows cols width n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vmul" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate0Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest rows cols width n initial).property)
  rw [same]
  simp only [candidate0Execution]
  exact dense_frame n "candidate_vmul" _ _ q offset outside
#axiomsClean candidate0_frame_run

theorem candidate1_frame_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 rows cols width n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vmul_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate1Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest rows cols width n initial).property)
  rw [same]
  simp only [candidate1Execution]
  exact dense_frame n "candidate_vmul_1" _ _ q offset outside
#axiomsClean candidate1_frame_run

theorem candidate2_frame_run (rest : Algebra Carrier) (rows cols width : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 rows cols width).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vmm" ∨ rows*cols≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate2Execution rest rows cols width initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest rows cols width initial).property)
  rw [same]
  simp only [candidate2Execution]
  exact FP.DenseTile.matrix_frame rows cols "candidate_vmm" _ _ q offset outside
#axiomsClean candidate2_frame_run

theorem candidate3_frame_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 rows cols width n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate3Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest rows cols width n initial).property)
  rw [same]
  simp only [candidate3Execution]
  exact dense_frame n "candidate_vto_copy" _ _ q offset outside
#axiomsClean candidate3_frame_run

theorem candidate4_frame_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate4 rows cols width n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vadd" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate4Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate4Execution rest rows cols width n initial).property)
  rw [same]
  simp only [candidate4Execution]
  exact dense_frame n "candidate_vadd" _ _ q offset outside
#axiomsClean candidate4_frame_run

theorem candidate5_frame_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate5 rows cols width n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate5Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate5Execution rest rows cols width n initial).property)
  rw [same]
  simp only [candidate5Execution]
  exact dense_frame n "candidate_vto_copy_1" _ _ q offset outside
#axiomsClean candidate5_frame_run

theorem candidate6_frame_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate6 rows cols width n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final=(candidate6Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate6Execution rest rows cols width n initial).property)
  rw [same]
  simp only [candidate6Execution]
  exact dense_frame n "out" _ _ q offset outside
#axiomsClean candidate6_frame_run

#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph

namespace VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem original0_at_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original0 rows cols width n).surfaceBody initial = some final) (i : Fin (n)) :
    final.mem "vmul" i.val = Cell.mk .bf16 (mul16 (Cell.read .bf16 (initial.mem "parameter0" (index cols width i.val))) (value16 scale16)) := by
  have same : final=(original0Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest rows cols width n initial).property)
  rw [same]
  exact original0_at rest rows cols width n initial i
#axiomsClean original0_at_run

theorem original1_at_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original1 rows cols width n).surfaceBody initial = some final) (i : Fin (n)) :
    final.mem "vmul_1" i.val = Cell.mk .bf16 (mul16 (Cell.read .bf16 (initial.mem "parameter1" (i.val))) (value16 scale16)) := by
  have same : final=(original1Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest rows cols width n initial).property)
  rw [same]
  exact original1_at rest rows cols width n initial i
#axiomsClean original1_at_run

theorem original2_at_run (rest : Algebra Carrier) (rows cols width : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 rows cols width).surfaceBody initial = some final) (i : Fin (rows*cols)) :
    final.mem "vaddmm" i.val = Cell.mk .bf16 (narrow (add32 (dotValues rest initial "vmul" rows cols width (FP.DenseTile.matrixIndex rows cols i.val i.isLt)) (mul32 (widen (Cell.read .bf16 (initial.mem "vmul_1" ((i.val%cols)%cols)))) (value32 (FP.ScalarOpsLaws.one .fp32))))) := by
  have same : final=(original2Execution rest rows cols width initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest rows cols width initial).property)
  rw [same]
  exact original2_at rest rows cols width initial i
#axiomsClean original2_at_run

theorem original3_at_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 rows cols width n).surfaceBody initial = some final) (i : Fin (n)) :
    final.mem "out" i.val = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vaddmm" (index rows cols i.val)))) := by
  have same : final=(original3Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest rows cols width n initial).property)
  rw [same]
  exact original3_at rest rows cols width n initial i
#axiomsClean original3_at_run

theorem candidate0_at_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 rows cols width n).surfaceBody initial = some final) (i : Fin (n)) :
    final.mem "candidate_vmul" i.val = Cell.mk .bf16 (mul16 (Cell.read .bf16 (initial.mem "parameter0" (index cols width i.val))) (value16 scale16)) := by
  have same : final=(candidate0Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest rows cols width n initial).property)
  rw [same]
  exact candidate0_at rest rows cols width n initial i
#axiomsClean candidate0_at_run

theorem candidate1_at_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 rows cols width n).surfaceBody initial = some final) (i : Fin (n)) :
    final.mem "candidate_vmul_1" i.val = Cell.mk .bf16 (mul16 (Cell.read .bf16 (initial.mem "parameter1" (i.val))) (value16 scale16)) := by
  have same : final=(candidate1Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest rows cols width n initial).property)
  rw [same]
  exact candidate1_at rest rows cols width n initial i
#axiomsClean candidate1_at_run

theorem candidate2_at_run (rest : Algebra Carrier) (rows cols width : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 rows cols width).surfaceBody initial = some final) (i : Fin (rows*cols)) :
    final.mem "candidate_vmm" i.val = Cell.mk .real ((dotValues rest initial "candidate_vmul" rows cols width (FP.DenseTile.matrixIndex rows cols i.val i.isLt))) := by
  have same : final=(candidate2Execution rest rows cols width initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest rows cols width initial).property)
  rw [same]
  exact candidate2_at rest rows cols width initial i
#axiomsClean candidate2_at_run

theorem candidate3_at_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 rows cols width n).surfaceBody initial = some final) (i : Fin (n)) :
    final.mem "candidate_vto_copy" i.val = Cell.mk .real (widen (Cell.read .bf16 (initial.mem "candidate_vmul_1" (i.val)))) := by
  have same : final=(candidate3Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest rows cols width n initial).property)
  rw [same]
  exact candidate3_at rest rows cols width n initial i
#axiomsClean candidate3_at_run

theorem candidate4_at_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate4 rows cols width n).surfaceBody initial = some final) (i : Fin (n)) :
    final.mem "candidate_vadd" i.val = Cell.mk .real (add32 (Cell.read .real (initial.mem "candidate_vmm" (index rows cols i.val))) (Cell.read .real (initial.mem "candidate_vto_copy" (i.val%cols)))) := by
  have same : final=(candidate4Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate4Execution rest rows cols width n initial).property)
  rw [same]
  exact candidate4_at rest rows cols width n initial i
#axiomsClean candidate4_at_run

theorem candidate5_at_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate5 rows cols width n).surfaceBody initial = some final) (i : Fin (n)) :
    final.mem "candidate_vto_copy_1" i.val = Cell.mk .bf16 (narrow (Cell.read .real (initial.mem "candidate_vadd" (index rows cols i.val)))) := by
  have same : final=(candidate5Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate5Execution rest rows cols width n initial).property)
  rw [same]
  exact candidate5_at rest rows cols width n initial i
#axiomsClean candidate5_at_run

theorem candidate6_at_run (rest : Algebra Carrier) (rows cols width n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate6 rows cols width n).surfaceBody initial = some final) (i : Fin (n)) :
    final.mem "out" i.val = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "candidate_vto_copy_1" (index rows cols i.val)))) := by
  have same : final=(candidate6Execution rest rows cols width n initial).val :=
    Option.some.inj (executed.symm.trans (candidate6Execution rest rows cols width n initial).property)
  rw [same]
  exact candidate6_at rest rows cols width n initial i
#axiomsClean candidate6_at_run

end
end VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph

namespace VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem weights_equal (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier)
    (o : OriginalTrace rest rows cols width initial) (c : CandidateTrace rest rows cols width initial)
    (i : Fin (cols*width)) : o.s1.mem "vmul" i.val=c.s1.mem "candidate_vmul" i.val := by
  rw [original1_frame_run rest rows cols width cols o.s0 o.s1 o.h1 "vmul" i.val (Or.inl (by decide)),
    candidate1_frame_run rest rows cols width cols c.s0 c.s1 c.h1 "candidate_vmul" i.val (Or.inl (by decide)),
    original0_at_run rest rows cols width (cols*width) initial o.s0 o.h0 i,
    candidate0_at_run rest rows cols width (cols*width) initial c.s0 c.h0 i]

theorem original_bias (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier)
    (o : OriginalTrace rest rows cols width initial) (i : Fin cols) :
    Cell.read .bf16 (o.s1.mem "vmul_1" i.val)=
      mul16 (Cell.read .bf16 (initial.mem "parameter1" i.val)) (value16 scale16) := by
  rw [original1_at_run rest rows cols width cols o.s0 o.s1 o.h1 i,
    original0_frame_run rest rows cols width (cols*width) initial o.s0 o.h0 "parameter1" i.val (Or.inl (by decide))]
  exact Cell.read_same _ _

theorem candidate_bias (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier)
    (c : CandidateTrace rest rows cols width initial) (i : Fin cols) :
    Cell.read .bf16 (c.s1.mem "candidate_vmul_1" i.val)=
      mul16 (Cell.read .bf16 (initial.mem "parameter1" i.val)) (value16 scale16) := by
  rw [candidate1_at_run rest rows cols width cols c.s0 c.s1 c.h1 i,
    candidate0_frame_run rest rows cols width (cols*width) initial c.s0 c.h0 "parameter1" i.val (Or.inl (by decide))]
  exact Cell.read_same _ _

theorem trace_dots_equal (rest : Algebra Carrier) (rows cols width : Nat) (pc : 0<cols) (pw : 0<width)
    (initial : State Carrier) (o : OriginalTrace rest rows cols width initial)
    (c : CandidateTrace rest rows cols width initial) :
    dotValues rest o.s1 "vmul" rows cols width = dotValues rest c.s1 "candidate_vmul" rows cols width := by
  unfold dotValues
  apply congrArg₂
  · funext j
    simp only [leftValues]
    rw [original1_frame_run rest rows cols width cols o.s0 o.s1 o.h1 "input0" _ (Or.inl (by decide)),
      original0_frame_run rest rows cols width (cols*width) initial o.s0 o.h0 "input0" _ (Or.inl (by decide)),
      candidate1_frame_run rest rows cols width cols c.s0 c.s1 c.h1 "input0" _ (Or.inl (by decide)),
      candidate0_frame_run rest rows cols width (cols*width) initial c.s0 c.h0 "input0" _ (Or.inl (by decide))]
  · funext j
    have bound := VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt
      cols width j.2.1.val j.1.val pc pw
    exact congrArg (Cell.read .bf16) (weights_equal rest rows cols width initial o c ⟨_,bound⟩)

theorem widened_mul_one (a : Carrier) :
    mul32 (widen a) (value32 (FP.ScalarOpsLaws.one .fp32))=widen a :=
  congrArg value32 (widen_one a.1)

theorem original_output (rest : Algebra Carrier) (rows cols width : Nat) (pc : 0<cols)
    (initial : State Carrier) (o : OriginalTrace rest rows cols width initial) (i : Fin (rows*cols)) :
    o.s3.mem "out" i.val=Cell.mk .bf16
      (narrow (add32
        (dotValues rest o.s1 "vmul" rows cols width (FP.DenseTile.matrixIndex rows cols i.val i.isLt))
        (widen (mul16 (Cell.read .bf16 (initial.mem "parameter1" (i.val%cols))) (value16 scale16))))) := by
  rw [original3_at_run rest rows cols width (rows*cols) o.s2 o.s3 o.h3 i,index_eq rows cols pc i,
    original2_at_run rest rows cols width o.s1 o.s2 o.h2 i]
  simp only [Cell.read_same,Nat.mod_mod]
  rw [original_bias rest rows cols width initial o ⟨i.val%cols,Nat.mod_lt _ pc⟩]
  rw [widened_mul_one]

theorem candidate_output (rest : Algebra Carrier) (rows cols width : Nat) (pc : 0<cols)
    (initial : State Carrier) (c : CandidateTrace rest rows cols width initial) (i : Fin (rows*cols)) :
    c.s6.mem "out" i.val=Cell.mk .bf16
      (narrow (add32
        (dotValues rest c.s1 "candidate_vmul" rows cols width (FP.DenseTile.matrixIndex rows cols i.val i.isLt))
        (widen (mul16 (Cell.read .bf16 (initial.mem "parameter1" (i.val%cols))) (value16 scale16))))) := by
  rw [candidate6_at_run rest rows cols width (rows*cols) c.s5 c.s6 c.h6 i,index_eq rows cols pc i,
    candidate5_at_run rest rows cols width (rows*cols) c.s4 c.s5 c.h5 i]
  simp only [Cell.read_same]
  rw [index_eq rows cols pc i,candidate4_at_run rest rows cols width (rows*cols) c.s3 c.s4 c.h4 i,
    index_eq rows cols pc i]
  simp only [Cell.read_same]
  rw [candidate3_frame_run rest rows cols width cols c.s2 c.s3 c.h3 "candidate_vmm" i.val (Or.inl (by decide)),
    candidate2_at_run rest rows cols width c.s1 c.s2 c.h2 i,
    candidate3_at_run rest rows cols width cols c.s2 c.s3 c.h3 ⟨i.val%cols,Nat.mod_lt _ pc⟩]
  simp only [Cell.read_same]
  rw [candidate2_frame_run rest rows cols width c.s1 c.s2 c.h2 "candidate_vmul_1" (i.val%cols) (Or.inl (by decide)),
    candidate_bias rest rows cols width initial c ⟨i.val%cols,Nat.mod_lt _ pc⟩]

theorem outputs_equal (rest : Algebra Carrier) (rows cols width : Nat) (pc : 0<cols) (pw : 0<width)
    (initial : State Carrier) (o : OriginalTrace rest rows cols width initial)
    (c : CandidateTrace rest rows cols width initial) (i : Fin (rows*cols)) :
    o.s3.mem "out" i.val=c.s6.mem "out" i.val := by
  rw [original_output rest rows cols width pc initial o i,candidate_output rest rows cols width pc initial c i,
    trace_dots_equal rest rows cols width pc pw initial o c]

#axiomsClean weights_equal
#axiomsClean original_bias
#axiomsClean candidate_bias
#axiomsClean trace_dots_equal
#axiomsClean widened_mul_one
#axiomsClean original_output
#axiomsClean candidate_output
#axiomsClean outputs_equal
end
end VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph

namespace VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem original0_safe (rest : Algebra Carrier) (rows cols width n : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : cols*width≤bounds "parameter0")
    (hw : n≤bounds "vmul") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original0 rows cols width n).surfaceBody initial := by
  simp [original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt cols width (i.val/width) i.val pc pw).trans_le hr0
  · intro i
    exact i.isLt.trans_le hw

theorem original1_safe (rest : Algebra Carrier) (rows cols width n : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : n≤bounds "parameter1")
    (hw : n≤bounds "vmul_1") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original1 rows cols width n).surfaceBody initial := by
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (i.isLt).trans_le hr0
  · intro i
    exact i.isLt.trans_le hw

theorem original2_safe (rest : Algebra Carrier) (rows cols width : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : rows*width≤bounds "input0") (hr1 : cols*width≤bounds "vmul") (hr2 : cols≤bounds "vmul_1")
    (hw : rows*cols≤bounds "vaddmm") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original2 rows cols width).surfaceBody initial := by
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt rows width i.val k.val pr pw).trans_le hr0
  · intro i k
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt cols width k.val i.val pc pw).trans_le hr1
  · simp [Safety.addressSafe,Safety.maskActive,evalOp_unfold,State.setReg,numeric,
      integralMod,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,bop]
    intro i
    exact (Nat.mod_lt i.val pc).trans_le hr2
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem original3_safe (rest : Algebra Carrier) (rows cols width n : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : rows*cols≤bounds "vaddmm")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (original3 rows cols width n).surfaceBody initial := by
  simp [original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt rows cols (i.val/cols) i.val pr pc).trans_le hr0
  · intro i
    exact i.isLt.trans_le hw

theorem candidate0_safe (rest : Algebra Carrier) (rows cols width n : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : cols*width≤bounds "parameter0")
    (hw : n≤bounds "candidate_vmul") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate0 rows cols width n).surfaceBody initial := by
  simp [candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt cols width (i.val/width) i.val pc pw).trans_le hr0
  · intro i
    exact i.isLt.trans_le hw

theorem candidate1_safe (rest : Algebra Carrier) (rows cols width n : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : n≤bounds "parameter1")
    (hw : n≤bounds "candidate_vmul_1") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate1 rows cols width n).surfaceBody initial := by
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (i.isLt).trans_le hr0
  · intro i
    exact i.isLt.trans_le hw

theorem candidate2_safe (rest : Algebra Carrier) (rows cols width : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : rows*width≤bounds "input0") (hr1 : cols*width≤bounds "candidate_vmul")
    (hw : rows*cols≤bounds "candidate_vmm") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate2 rows cols width).surfaceBody initial := by
  simp [candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i k
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt rows width i.val k.val pr pw).trans_le hr0
  · intro i k
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt cols width k.val i.val pc pw).trans_le hr1
  · intro i j
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.linear_lt rows cols i j).trans_le hw

theorem candidate3_safe (rest : Algebra Carrier) (rows cols width n : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : n≤bounds "candidate_vmul_1")
    (hw : n≤bounds "candidate_vto_copy") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate3 rows cols width n).surfaceBody initial := by
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact i.isLt.trans_le hr0
  · intro i
    exact i.isLt.trans_le hw

theorem candidate4_safe (rest : Algebra Carrier) (rows cols width n : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : rows*cols≤bounds "candidate_vmm") (hr1 : cols≤bounds "candidate_vto_copy")
    (hw : n≤bounds "candidate_vadd") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate4 rows cols width n).surfaceBody initial := by
  simp [candidate4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt rows cols (i.val/cols) i.val pr pc).trans_le hr0
  · intro i
    exact (Nat.mod_lt i.val pc).trans_le hr1
  · intro i
    exact i.isLt.trans_le hw

theorem candidate5_safe (rest : Algebra Carrier) (rows cols width n : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : rows*cols≤bounds "candidate_vadd")
    (hw : n≤bounds "candidate_vto_copy_1") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate5 rows cols width n).surfaceBody initial := by
  simp [candidate5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt rows cols (i.val/cols) i.val pr pc).trans_le hr0
  · intro i
    exact i.isLt.trans_le hw

theorem candidate6_safe (rest : Algebra Carrier) (rows cols width n : Nat) (pr : 0<rows) (pc : 0<cols) (pw : 0<width)
    (bounds : RegionName → Nat) (hr0 : rows*cols≤bounds "candidate_vto_copy_1")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidate6 rows cols width n).surfaceBody initial := by
  simp [candidate6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape,dot_supported]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals try exact True.intro
  · intro i
    exact (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.productIndex_lt rows cols (i.val/cols) i.val pr pc).trans_le hr0
  · intro i
    exact i.isLt.trans_le hw

theorem original_trace_safe (rest : Algebra Carrier) (rows cols width : Nat)
    (pr : 0<rows) (pc : 0<cols) (pw : 0<width) (bounds : RegionName → Nat)
    (h0 : cols*width≤bounds "parameter0")
    (h1 : cols≤bounds "parameter1")
    (h2 : rows*width≤bounds "input0")
    (h3 : cols*width≤bounds "vmul")
    (h4 : cols≤bounds "vmul_1")
    (h5 : rows*cols≤bounds "vaddmm")
    (h6 : rows*cols≤bounds "out")
    (initial : State Carrier) (t : OriginalTrace rest rows cols width initial) :
    Safety.traceSafeList (model rest) bounds (originalSource rows cols width).surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe rest (rows) (cols) (width) (cols*width) pr pc pw bounds h0 h3 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe rest (rows) (cols) (width) (cols) pr pc pw bounds h1 h4 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe rest (rows) (cols) (width) pr pc pw bounds h2 h3 h4 h5 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  exact original3_safe rest (rows) (cols) (width) (rows*cols) pr pc pw bounds h5 h6 t.s2

theorem candidate_trace_safe (rest : Algebra Carrier) (rows cols width : Nat)
    (pr : 0<rows) (pc : 0<cols) (pw : 0<width) (bounds : RegionName → Nat)
    (h0 : cols*width≤bounds "parameter0")
    (h1 : cols≤bounds "parameter1")
    (h2 : rows*width≤bounds "input0")
    (h3 : cols*width≤bounds "candidate_vmul")
    (h4 : cols≤bounds "candidate_vmul_1")
    (h5 : rows*cols≤bounds "candidate_vmm")
    (h6 : cols≤bounds "candidate_vto_copy")
    (h7 : rows*cols≤bounds "candidate_vadd")
    (h8 : rows*cols≤bounds "candidate_vto_copy_1")
    (h9 : rows*cols≤bounds "out")
    (initial : State Carrier) (t : CandidateTrace rest rows cols width initial) :
    Safety.traceSafeList (model rest) bounds (candidateSource rows cols width).surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe rest (rows) (cols) (width) (cols*width) pr pc pw bounds h0 h3 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe rest (rows) (cols) (width) (cols) pr pc pw bounds h1 h4 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe rest (rows) (cols) (width) pr pc pw bounds h2 h3 h5 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨candidate3_safe rest (rows) (cols) (width) (cols) pr pc pw bounds h4 h6 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨candidate4_safe rest (rows) (cols) (width) (rows*cols) pr pc pw bounds h5 h6 h7 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨candidate5_safe rest (rows) (cols) (width) (rows*cols) pr pc pw bounds h7 h8 t.s4,?_⟩
  intro z5 hz5
  have eq5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  exact candidate6_safe rest (rows) (cols) (width) (rows*cols) pr pc pw bounds h8 h9 t.s5

#axiomsClean original0_safe

#axiomsClean original1_safe

#axiomsClean original2_safe

#axiomsClean original3_safe

#axiomsClean original_trace_safe

#axiomsClean candidate0_safe

#axiomsClean candidate1_safe

#axiomsClean candidate2_safe

#axiomsClean candidate3_safe

#axiomsClean candidate4_safe

#axiomsClean candidate5_safe

#axiomsClean candidate6_safe

#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph
namespace VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem original_trace_frame (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier)
    (t : OriginalTrace rest rows cols width initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"vmul" ∨ cols*width≤offset)
    (h1 : q≠"vmul_1" ∨ cols≤offset)
    (h2 : q≠"vaddmm" ∨ rows*cols≤offset)
    (h3 : q≠"out" ∨ rows*cols≤offset)
    : t.s3.mem q offset=initial.mem q offset := by
  rw [original3_frame_run rest (rows) (cols) (width) (rows*cols) t.s2 t.s3 t.h3 q offset h3]
  rw [original2_frame_run rest (rows) (cols) (width) t.s1 t.s2 t.h2 q offset h2]
  rw [original1_frame_run rest (rows) (cols) (width) (cols) t.s0 t.s1 t.h1 q offset h1]
  rw [original0_frame_run rest (rows) (cols) (width) (cols*width) initial t.s0 t.h0 q offset h0]
#axiomsClean original_trace_frame

theorem candidate_trace_frame (rest : Algebra Carrier) (rows cols width : Nat) (initial : State Carrier)
    (t : CandidateTrace rest rows cols width initial) (q : RegionName) (offset : Nat)
    (h0 : q≠"candidate_vmul" ∨ cols*width≤offset)
    (h1 : q≠"candidate_vmul_1" ∨ cols≤offset)
    (h2 : q≠"candidate_vmm" ∨ rows*cols≤offset)
    (h3 : q≠"candidate_vto_copy" ∨ cols≤offset)
    (h4 : q≠"candidate_vadd" ∨ rows*cols≤offset)
    (h5 : q≠"candidate_vto_copy_1" ∨ rows*cols≤offset)
    (h6 : q≠"out" ∨ rows*cols≤offset)
    : t.s6.mem q offset=initial.mem q offset := by
  rw [candidate6_frame_run rest (rows) (cols) (width) (rows*cols) t.s5 t.s6 t.h6 q offset h6]
  rw [candidate5_frame_run rest (rows) (cols) (width) (rows*cols) t.s4 t.s5 t.h5 q offset h5]
  rw [candidate4_frame_run rest (rows) (cols) (width) (rows*cols) t.s3 t.s4 t.h4 q offset h4]
  rw [candidate3_frame_run rest (rows) (cols) (width) (cols) t.s2 t.s3 t.h3 q offset h3]
  rw [candidate2_frame_run rest (rows) (cols) (width) t.s1 t.s2 t.h2 q offset h2]
  rw [candidate1_frame_run rest (rows) (cols) (width) (cols) t.s0 t.s1 t.h1 q offset h1]
  rw [candidate0_frame_run rest (rows) (cols) (width) (cols*width) initial t.s0 t.h0 q offset h0]
#axiomsClean candidate_trace_frame

end
end VeriTile.Bench.PretrainKernels.local_triton_matmul.SourceGraph.Graph
