import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Kernels
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def originalSource : ComputeKernel := VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.Kernels.original

def original0 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r0_z = tl.arange($(512))
    r0_value = tl.load($(input0_ptr) + r0_z, dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(512)])
    tl.store($(vto_copy_ptr) + r0_z, r0_value)
  }

def original0Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original0.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original0Execution

def original1 : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vlinalg_vector_norm_ptr : RegionName := "vlinalg_vector_norm"
  triton {
    r1_z = tl.arange($(1))
    r1_lane = tl.arange($(512))
    r1_value = tl.sqrt(tl.sum(tl.load($(vto_copy_ptr) + r1_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_ptr) + r1_lane[None, :], dtype=tl.float32), axis=1))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(1)])
    tl.store($(vlinalg_vector_norm_ptr) + r1_z, r1_value)
  }

def original1Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original1.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original1Execution

def original2 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    r2_z = tl.arange($(512))
    r2_value = tl.load($(input0_ptr) + (r2_z + $(512)), dtype=tl.bfloat16)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(512)])
    tl.store($(vto_copy_1_ptr) + r2_z, r2_value)
  }

def original2Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original2.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original2Execution

def original3 : ComputeKernel :=
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vlinalg_vector_norm_1_ptr : RegionName := "vlinalg_vector_norm_1"
  triton {
    r3_z = tl.arange($(1))
    r3_lane = tl.arange($(512))
    r3_value = tl.sqrt(tl.sum(tl.load($(vto_copy_1_ptr) + r3_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_1_ptr) + r3_lane[None, :], dtype=tl.float32), axis=1))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(1)])
    tl.store($(vlinalg_vector_norm_1_ptr) + r3_z, r3_value)
  }

def original3Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original3.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original3Execution

def original4 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r4_z = tl.arange($(512))
    r4_value = tl.load($(input0_ptr) + (r4_z + $(1024)), dtype=tl.bfloat16)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(512)])
    tl.store($(vto_copy_2_ptr) + r4_z, r4_value)
  }

def original4Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original4.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original4Execution

def original5 : ComputeKernel :=
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vlinalg_vector_norm_2_ptr : RegionName := "vlinalg_vector_norm_2"
  triton {
    r5_z = tl.arange($(1))
    r5_lane = tl.arange($(512))
    r5_value = tl.sqrt(tl.sum(tl.load($(vto_copy_2_ptr) + r5_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_2_ptr) + r5_lane[None, :], dtype=tl.float32), axis=1))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(1)])
    tl.store($(vlinalg_vector_norm_2_ptr) + r5_z, r5_value)
  }

def original5Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original5.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original5Execution

def original6 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r6_z = tl.arange($(512))
    r6_value = tl.load($(input0_ptr) + (r6_z + $(1536)), dtype=tl.bfloat16)
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(512)])
    tl.store($(vto_copy_3_ptr) + r6_z, r6_value)
  }

def original6Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original6.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original6Execution

def original7 : ComputeKernel :=
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vlinalg_vector_norm_3_ptr : RegionName := "vlinalg_vector_norm_3"
  triton {
    r7_z = tl.arange($(1))
    r7_lane = tl.arange($(512))
    r7_value = tl.sqrt(tl.sum(tl.load($(vto_copy_3_ptr) + r7_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_3_ptr) + r7_lane[None, :], dtype=tl.float32), axis=1))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(1)])
    tl.store($(vlinalg_vector_norm_3_ptr) + r7_z, r7_value)
  }

def original7Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original7.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original7Execution

def original8 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  triton {
    r8_z = tl.arange($(512))
    r8_value = tl.load($(input0_ptr) + (r8_z + $(2048)), dtype=tl.bfloat16)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(512)])
    tl.store($(vto_copy_4_ptr) + r8_z, r8_value)
  }

def original8Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original8.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original8Execution

def original9 : ComputeKernel :=
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vlinalg_vector_norm_4_ptr : RegionName := "vlinalg_vector_norm_4"
  triton {
    r9_z = tl.arange($(1))
    r9_lane = tl.arange($(512))
    r9_value = tl.sqrt(tl.sum(tl.load($(vto_copy_4_ptr) + r9_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_4_ptr) + r9_lane[None, :], dtype=tl.float32), axis=1))
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(1)])
    tl.store($(vlinalg_vector_norm_4_ptr) + r9_z, r9_value)
  }

def original9Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original9.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original9Execution

def original10 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  triton {
    r10_z = tl.arange($(512))
    r10_value = tl.load($(input0_ptr) + (r10_z + $(2560)), dtype=tl.bfloat16)
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(512)])
    tl.store($(vto_copy_5_ptr) + r10_z, r10_value)
  }

def original10Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original10.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original10Execution

def original11 : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vlinalg_vector_norm_5_ptr : RegionName := "vlinalg_vector_norm_5"
  triton {
    r11_z = tl.arange($(1))
    r11_lane = tl.arange($(512))
    r11_value = tl.sqrt(tl.sum(tl.load($(vto_copy_5_ptr) + r11_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_5_ptr) + r11_lane[None, :], dtype=tl.float32), axis=1))
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(1)])
    tl.store($(vlinalg_vector_norm_5_ptr) + r11_z, r11_value)
  }

def original11Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original11.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original11Execution

def original12 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  triton {
    r12_z = tl.arange($(512))
    r12_value = tl.load($(input0_ptr) + (r12_z + $(3072)), dtype=tl.bfloat16)
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(512)])
    tl.store($(vto_copy_6_ptr) + r12_z, r12_value)
  }

def original12Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original12.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original12Execution

def original13 : ComputeKernel :=
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vlinalg_vector_norm_6_ptr : RegionName := "vlinalg_vector_norm_6"
  triton {
    r13_z = tl.arange($(1))
    r13_lane = tl.arange($(512))
    r13_value = tl.sqrt(tl.sum(tl.load($(vto_copy_6_ptr) + r13_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_6_ptr) + r13_lane[None, :], dtype=tl.float32), axis=1))
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(1)])
    tl.store($(vlinalg_vector_norm_6_ptr) + r13_z, r13_value)
  }

def original13Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original13.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original13Execution

def original14 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_7_ptr : RegionName := "vto_copy_7"
  triton {
    r14_z = tl.arange($(512))
    r14_value = tl.load($(input0_ptr) + (r14_z + $(3584)), dtype=tl.bfloat16)
    r14_value = r14_value.to(tl.float32)
    r14_value = tl.broadcast_to(r14_value, [$(512)])
    tl.store($(vto_copy_7_ptr) + r14_z, r14_value)
  }

def original14Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original14.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original14Execution

def original15 : ComputeKernel :=
  let vto_copy_7_ptr : RegionName := "vto_copy_7"
  let vlinalg_vector_norm_7_ptr : RegionName := "vlinalg_vector_norm_7"
  triton {
    r15_z = tl.arange($(1))
    r15_lane = tl.arange($(512))
    r15_value = tl.sqrt(tl.sum(tl.load($(vto_copy_7_ptr) + r15_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_7_ptr) + r15_lane[None, :], dtype=tl.float32), axis=1))
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(1)])
    tl.store($(vlinalg_vector_norm_7_ptr) + r15_z, r15_value)
  }

def original15Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original15.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original15Execution

def original16 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_8_ptr : RegionName := "vto_copy_8"
  triton {
    r16_z = tl.arange($(512))
    r16_value = tl.load($(input0_ptr) + (r16_z + $(4096)), dtype=tl.bfloat16)
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(512)])
    tl.store($(vto_copy_8_ptr) + r16_z, r16_value)
  }

def original16Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original16.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original16Execution

def original17 : ComputeKernel :=
  let vto_copy_8_ptr : RegionName := "vto_copy_8"
  let vlinalg_vector_norm_8_ptr : RegionName := "vlinalg_vector_norm_8"
  triton {
    r17_z = tl.arange($(1))
    r17_lane = tl.arange($(512))
    r17_value = tl.sqrt(tl.sum(tl.load($(vto_copy_8_ptr) + r17_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_8_ptr) + r17_lane[None, :], dtype=tl.float32), axis=1))
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(1)])
    tl.store($(vlinalg_vector_norm_8_ptr) + r17_z, r17_value)
  }

def original17Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original17.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original17Execution

def original18 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_9_ptr : RegionName := "vto_copy_9"
  triton {
    r18_z = tl.arange($(512))
    r18_value = tl.load($(input0_ptr) + (r18_z + $(4608)), dtype=tl.bfloat16)
    r18_value = r18_value.to(tl.float32)
    r18_value = tl.broadcast_to(r18_value, [$(512)])
    tl.store($(vto_copy_9_ptr) + r18_z, r18_value)
  }

def original18Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original18.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original18Execution

def original19 : ComputeKernel :=
  let vto_copy_9_ptr : RegionName := "vto_copy_9"
  let vlinalg_vector_norm_9_ptr : RegionName := "vlinalg_vector_norm_9"
  triton {
    r19_z = tl.arange($(1))
    r19_lane = tl.arange($(512))
    r19_value = tl.sqrt(tl.sum(tl.load($(vto_copy_9_ptr) + r19_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_9_ptr) + r19_lane[None, :], dtype=tl.float32), axis=1))
    r19_value = r19_value.to(tl.float32)
    r19_value = tl.broadcast_to(r19_value, [$(1)])
    tl.store($(vlinalg_vector_norm_9_ptr) + r19_z, r19_value)
  }

def original19Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original19.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original19Execution

def original20 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_10_ptr : RegionName := "vto_copy_10"
  triton {
    r20_z = tl.arange($(512))
    r20_value = tl.load($(input0_ptr) + (r20_z + $(5120)), dtype=tl.bfloat16)
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(512)])
    tl.store($(vto_copy_10_ptr) + r20_z, r20_value)
  }

def original20Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original20.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original20Execution

def original21 : ComputeKernel :=
  let vto_copy_10_ptr : RegionName := "vto_copy_10"
  let vlinalg_vector_norm_10_ptr : RegionName := "vlinalg_vector_norm_10"
  triton {
    r21_z = tl.arange($(1))
    r21_lane = tl.arange($(512))
    r21_value = tl.sqrt(tl.sum(tl.load($(vto_copy_10_ptr) + r21_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_10_ptr) + r21_lane[None, :], dtype=tl.float32), axis=1))
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(1)])
    tl.store($(vlinalg_vector_norm_10_ptr) + r21_z, r21_value)
  }

def original21Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original21.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original21Execution

def original22 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_11_ptr : RegionName := "vto_copy_11"
  triton {
    r22_z = tl.arange($(512))
    r22_value = tl.load($(input0_ptr) + (r22_z + $(5632)), dtype=tl.bfloat16)
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(512)])
    tl.store($(vto_copy_11_ptr) + r22_z, r22_value)
  }

def original22Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original22.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original22Execution

def original23 : ComputeKernel :=
  let vto_copy_11_ptr : RegionName := "vto_copy_11"
  let vlinalg_vector_norm_11_ptr : RegionName := "vlinalg_vector_norm_11"
  triton {
    r23_z = tl.arange($(1))
    r23_lane = tl.arange($(512))
    r23_value = tl.sqrt(tl.sum(tl.load($(vto_copy_11_ptr) + r23_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_11_ptr) + r23_lane[None, :], dtype=tl.float32), axis=1))
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(1)])
    tl.store($(vlinalg_vector_norm_11_ptr) + r23_z, r23_value)
  }

def original23Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original23.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original23Execution

def original24 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_12_ptr : RegionName := "vto_copy_12"
  triton {
    r24_z = tl.arange($(512))
    r24_value = tl.load($(input0_ptr) + (r24_z + $(6144)), dtype=tl.bfloat16)
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(512)])
    tl.store($(vto_copy_12_ptr) + r24_z, r24_value)
  }

def original24Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original24.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original24Execution

def original25 : ComputeKernel :=
  let vto_copy_12_ptr : RegionName := "vto_copy_12"
  let vlinalg_vector_norm_12_ptr : RegionName := "vlinalg_vector_norm_12"
  triton {
    r25_z = tl.arange($(1))
    r25_lane = tl.arange($(512))
    r25_value = tl.sqrt(tl.sum(tl.load($(vto_copy_12_ptr) + r25_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_12_ptr) + r25_lane[None, :], dtype=tl.float32), axis=1))
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(1)])
    tl.store($(vlinalg_vector_norm_12_ptr) + r25_z, r25_value)
  }

def original25Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original25.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original25Execution

def original26 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_13_ptr : RegionName := "vto_copy_13"
  triton {
    r26_z = tl.arange($(512))
    r26_value = tl.load($(input0_ptr) + (r26_z + $(6656)), dtype=tl.bfloat16)
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(512)])
    tl.store($(vto_copy_13_ptr) + r26_z, r26_value)
  }

def original26Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original26.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original26Execution

def original27 : ComputeKernel :=
  let vto_copy_13_ptr : RegionName := "vto_copy_13"
  let vlinalg_vector_norm_13_ptr : RegionName := "vlinalg_vector_norm_13"
  triton {
    r27_z = tl.arange($(1))
    r27_lane = tl.arange($(512))
    r27_value = tl.sqrt(tl.sum(tl.load($(vto_copy_13_ptr) + r27_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_13_ptr) + r27_lane[None, :], dtype=tl.float32), axis=1))
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(1)])
    tl.store($(vlinalg_vector_norm_13_ptr) + r27_z, r27_value)
  }

def original27Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original27.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original27Execution

def original28 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_14_ptr : RegionName := "vto_copy_14"
  triton {
    r28_z = tl.arange($(512))
    r28_value = tl.load($(input0_ptr) + (r28_z + $(7168)), dtype=tl.bfloat16)
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(512)])
    tl.store($(vto_copy_14_ptr) + r28_z, r28_value)
  }

def original28Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original28.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original28Execution

def original29 : ComputeKernel :=
  let vto_copy_14_ptr : RegionName := "vto_copy_14"
  let vlinalg_vector_norm_14_ptr : RegionName := "vlinalg_vector_norm_14"
  triton {
    r29_z = tl.arange($(1))
    r29_lane = tl.arange($(512))
    r29_value = tl.sqrt(tl.sum(tl.load($(vto_copy_14_ptr) + r29_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_14_ptr) + r29_lane[None, :], dtype=tl.float32), axis=1))
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(1)])
    tl.store($(vlinalg_vector_norm_14_ptr) + r29_z, r29_value)
  }

def original29Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original29.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original29Execution

def original30 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_15_ptr : RegionName := "vto_copy_15"
  triton {
    r30_z = tl.arange($(512))
    r30_value = tl.load($(input0_ptr) + (r30_z + $(7680)), dtype=tl.bfloat16)
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(512)])
    tl.store($(vto_copy_15_ptr) + r30_z, r30_value)
  }

def original30Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original30.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original30Execution

def original31 : ComputeKernel :=
  let vto_copy_15_ptr : RegionName := "vto_copy_15"
  let vlinalg_vector_norm_15_ptr : RegionName := "vlinalg_vector_norm_15"
  triton {
    r31_z = tl.arange($(1))
    r31_lane = tl.arange($(512))
    r31_value = tl.sqrt(tl.sum(tl.load($(vto_copy_15_ptr) + r31_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_15_ptr) + r31_lane[None, :], dtype=tl.float32), axis=1))
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(1)])
    tl.store($(vlinalg_vector_norm_15_ptr) + r31_z, r31_value)
  }

def original31Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original31.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original31,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original31Execution

def original32 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_16_ptr : RegionName := "vto_copy_16"
  triton {
    r32_z = tl.arange($(512))
    r32_value = tl.load($(input0_ptr) + (r32_z + $(8192)), dtype=tl.bfloat16)
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(512)])
    tl.store($(vto_copy_16_ptr) + r32_z, r32_value)
  }

def original32Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original32.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original32Execution

def original33 : ComputeKernel :=
  let vto_copy_16_ptr : RegionName := "vto_copy_16"
  let vlinalg_vector_norm_16_ptr : RegionName := "vlinalg_vector_norm_16"
  triton {
    r33_z = tl.arange($(1))
    r33_lane = tl.arange($(512))
    r33_value = tl.sqrt(tl.sum(tl.load($(vto_copy_16_ptr) + r33_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_16_ptr) + r33_lane[None, :], dtype=tl.float32), axis=1))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(1)])
    tl.store($(vlinalg_vector_norm_16_ptr) + r33_z, r33_value)
  }

def original33Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original33.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original33Execution

def original34 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  triton {
    r34_z = tl.arange($(512))
    r34_value = tl.load($(input0_ptr) + (r34_z + $(8704)), dtype=tl.bfloat16)
    r34_value = r34_value.to(tl.float32)
    r34_value = tl.broadcast_to(r34_value, [$(512)])
    tl.store($(vto_copy_17_ptr) + r34_z, r34_value)
  }

def original34Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original34.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original34Execution

def original35 : ComputeKernel :=
  let vto_copy_17_ptr : RegionName := "vto_copy_17"
  let vlinalg_vector_norm_17_ptr : RegionName := "vlinalg_vector_norm_17"
  triton {
    r35_z = tl.arange($(1))
    r35_lane = tl.arange($(512))
    r35_value = tl.sqrt(tl.sum(tl.load($(vto_copy_17_ptr) + r35_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_17_ptr) + r35_lane[None, :], dtype=tl.float32), axis=1))
    r35_value = r35_value.to(tl.float32)
    r35_value = tl.broadcast_to(r35_value, [$(1)])
    tl.store($(vlinalg_vector_norm_17_ptr) + r35_z, r35_value)
  }

def original35Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original35.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original35Execution

def original36 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  triton {
    r36_z = tl.arange($(512))
    r36_value = tl.load($(input0_ptr) + (r36_z + $(9216)), dtype=tl.bfloat16)
    r36_value = r36_value.to(tl.float32)
    r36_value = tl.broadcast_to(r36_value, [$(512)])
    tl.store($(vto_copy_18_ptr) + r36_z, r36_value)
  }

def original36Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original36.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original36Execution

def original37 : ComputeKernel :=
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vlinalg_vector_norm_18_ptr : RegionName := "vlinalg_vector_norm_18"
  triton {
    r37_z = tl.arange($(1))
    r37_lane = tl.arange($(512))
    r37_value = tl.sqrt(tl.sum(tl.load($(vto_copy_18_ptr) + r37_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_18_ptr) + r37_lane[None, :], dtype=tl.float32), axis=1))
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(1)])
    tl.store($(vlinalg_vector_norm_18_ptr) + r37_z, r37_value)
  }

def original37Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original37.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original37Execution

def original38 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_19_ptr : RegionName := "vto_copy_19"
  triton {
    r38_z = tl.arange($(512))
    r38_value = tl.load($(input0_ptr) + (r38_z + $(9728)), dtype=tl.bfloat16)
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(512)])
    tl.store($(vto_copy_19_ptr) + r38_z, r38_value)
  }

def original38Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original38.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original38Execution

def original39 : ComputeKernel :=
  let vto_copy_19_ptr : RegionName := "vto_copy_19"
  let vlinalg_vector_norm_19_ptr : RegionName := "vlinalg_vector_norm_19"
  triton {
    r39_z = tl.arange($(1))
    r39_lane = tl.arange($(512))
    r39_value = tl.sqrt(tl.sum(tl.load($(vto_copy_19_ptr) + r39_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_19_ptr) + r39_lane[None, :], dtype=tl.float32), axis=1))
    r39_value = r39_value.to(tl.float32)
    r39_value = tl.broadcast_to(r39_value, [$(1)])
    tl.store($(vlinalg_vector_norm_19_ptr) + r39_z, r39_value)
  }

def original39Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original39.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original39Execution

def original40 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_20_ptr : RegionName := "vto_copy_20"
  triton {
    r40_z = tl.arange($(512))
    r40_value = tl.load($(input0_ptr) + (r40_z + $(10240)), dtype=tl.bfloat16)
    r40_value = r40_value.to(tl.float32)
    r40_value = tl.broadcast_to(r40_value, [$(512)])
    tl.store($(vto_copy_20_ptr) + r40_z, r40_value)
  }

def original40Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original40.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original40,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original40Execution

def original41 : ComputeKernel :=
  let vto_copy_20_ptr : RegionName := "vto_copy_20"
  let vlinalg_vector_norm_20_ptr : RegionName := "vlinalg_vector_norm_20"
  triton {
    r41_z = tl.arange($(1))
    r41_lane = tl.arange($(512))
    r41_value = tl.sqrt(tl.sum(tl.load($(vto_copy_20_ptr) + r41_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_20_ptr) + r41_lane[None, :], dtype=tl.float32), axis=1))
    r41_value = r41_value.to(tl.float32)
    r41_value = tl.broadcast_to(r41_value, [$(1)])
    tl.store($(vlinalg_vector_norm_20_ptr) + r41_z, r41_value)
  }

def original41Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original41.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original41Execution

def original42 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_21_ptr : RegionName := "vto_copy_21"
  triton {
    r42_z = tl.arange($(512))
    r42_value = tl.load($(input0_ptr) + (r42_z + $(10752)), dtype=tl.bfloat16)
    r42_value = r42_value.to(tl.float32)
    r42_value = tl.broadcast_to(r42_value, [$(512)])
    tl.store($(vto_copy_21_ptr) + r42_z, r42_value)
  }

def original42Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original42.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original42,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original42Execution

def original43 : ComputeKernel :=
  let vto_copy_21_ptr : RegionName := "vto_copy_21"
  let vlinalg_vector_norm_21_ptr : RegionName := "vlinalg_vector_norm_21"
  triton {
    r43_z = tl.arange($(1))
    r43_lane = tl.arange($(512))
    r43_value = tl.sqrt(tl.sum(tl.load($(vto_copy_21_ptr) + r43_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_21_ptr) + r43_lane[None, :], dtype=tl.float32), axis=1))
    r43_value = r43_value.to(tl.float32)
    r43_value = tl.broadcast_to(r43_value, [$(1)])
    tl.store($(vlinalg_vector_norm_21_ptr) + r43_z, r43_value)
  }

def original43Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original43.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original43Execution

def original44 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  triton {
    r44_z = tl.arange($(512))
    r44_value = tl.load($(input0_ptr) + (r44_z + $(11264)), dtype=tl.bfloat16)
    r44_value = r44_value.to(tl.float32)
    r44_value = tl.broadcast_to(r44_value, [$(512)])
    tl.store($(vto_copy_22_ptr) + r44_z, r44_value)
  }

def original44Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original44.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original44,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original44Execution

def original45 : ComputeKernel :=
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  let vlinalg_vector_norm_22_ptr : RegionName := "vlinalg_vector_norm_22"
  triton {
    r45_z = tl.arange($(1))
    r45_lane = tl.arange($(512))
    r45_value = tl.sqrt(tl.sum(tl.load($(vto_copy_22_ptr) + r45_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_22_ptr) + r45_lane[None, :], dtype=tl.float32), axis=1))
    r45_value = r45_value.to(tl.float32)
    r45_value = tl.broadcast_to(r45_value, [$(1)])
    tl.store($(vlinalg_vector_norm_22_ptr) + r45_z, r45_value)
  }

def original45Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original45.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original45,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original45Execution

def original46 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_23_ptr : RegionName := "vto_copy_23"
  triton {
    r46_z = tl.arange($(512))
    r46_value = tl.load($(input0_ptr) + (r46_z + $(11776)), dtype=tl.bfloat16)
    r46_value = r46_value.to(tl.float32)
    r46_value = tl.broadcast_to(r46_value, [$(512)])
    tl.store($(vto_copy_23_ptr) + r46_z, r46_value)
  }

def original46Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original46.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original46,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original46Execution

def original47 : ComputeKernel :=
  let vto_copy_23_ptr : RegionName := "vto_copy_23"
  let vlinalg_vector_norm_23_ptr : RegionName := "vlinalg_vector_norm_23"
  triton {
    r47_z = tl.arange($(1))
    r47_lane = tl.arange($(512))
    r47_value = tl.sqrt(tl.sum(tl.load($(vto_copy_23_ptr) + r47_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_23_ptr) + r47_lane[None, :], dtype=tl.float32), axis=1))
    r47_value = r47_value.to(tl.float32)
    r47_value = tl.broadcast_to(r47_value, [$(1)])
    tl.store($(vlinalg_vector_norm_23_ptr) + r47_z, r47_value)
  }

def original47Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original47.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original47,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original47Execution

def original48 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_24_ptr : RegionName := "vto_copy_24"
  triton {
    r48_z = tl.arange($(512))
    r48_value = tl.load($(input0_ptr) + (r48_z + $(12288)), dtype=tl.bfloat16)
    r48_value = r48_value.to(tl.float32)
    r48_value = tl.broadcast_to(r48_value, [$(512)])
    tl.store($(vto_copy_24_ptr) + r48_z, r48_value)
  }

def original48Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original48.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original48Execution

def original49 : ComputeKernel :=
  let vto_copy_24_ptr : RegionName := "vto_copy_24"
  let vlinalg_vector_norm_24_ptr : RegionName := "vlinalg_vector_norm_24"
  triton {
    r49_z = tl.arange($(1))
    r49_lane = tl.arange($(512))
    r49_value = tl.sqrt(tl.sum(tl.load($(vto_copy_24_ptr) + r49_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_24_ptr) + r49_lane[None, :], dtype=tl.float32), axis=1))
    r49_value = r49_value.to(tl.float32)
    r49_value = tl.broadcast_to(r49_value, [$(1)])
    tl.store($(vlinalg_vector_norm_24_ptr) + r49_z, r49_value)
  }

def original49Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original49.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original49Execution

def original50 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_25_ptr : RegionName := "vto_copy_25"
  triton {
    r50_z = tl.arange($(512))
    r50_value = tl.load($(input0_ptr) + (r50_z + $(12800)), dtype=tl.bfloat16)
    r50_value = r50_value.to(tl.float32)
    r50_value = tl.broadcast_to(r50_value, [$(512)])
    tl.store($(vto_copy_25_ptr) + r50_z, r50_value)
  }

def original50Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original50.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original50Execution

def original51 : ComputeKernel :=
  let vto_copy_25_ptr : RegionName := "vto_copy_25"
  let vlinalg_vector_norm_25_ptr : RegionName := "vlinalg_vector_norm_25"
  triton {
    r51_z = tl.arange($(1))
    r51_lane = tl.arange($(512))
    r51_value = tl.sqrt(tl.sum(tl.load($(vto_copy_25_ptr) + r51_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_25_ptr) + r51_lane[None, :], dtype=tl.float32), axis=1))
    r51_value = r51_value.to(tl.float32)
    r51_value = tl.broadcast_to(r51_value, [$(1)])
    tl.store($(vlinalg_vector_norm_25_ptr) + r51_z, r51_value)
  }

def original51Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original51.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original51Execution

def original52 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_26_ptr : RegionName := "vto_copy_26"
  triton {
    r52_z = tl.arange($(512))
    r52_value = tl.load($(input0_ptr) + (r52_z + $(13312)), dtype=tl.bfloat16)
    r52_value = r52_value.to(tl.float32)
    r52_value = tl.broadcast_to(r52_value, [$(512)])
    tl.store($(vto_copy_26_ptr) + r52_z, r52_value)
  }

def original52Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original52.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original52Execution

def original53 : ComputeKernel :=
  let vto_copy_26_ptr : RegionName := "vto_copy_26"
  let vlinalg_vector_norm_26_ptr : RegionName := "vlinalg_vector_norm_26"
  triton {
    r53_z = tl.arange($(1))
    r53_lane = tl.arange($(512))
    r53_value = tl.sqrt(tl.sum(tl.load($(vto_copy_26_ptr) + r53_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_26_ptr) + r53_lane[None, :], dtype=tl.float32), axis=1))
    r53_value = r53_value.to(tl.float32)
    r53_value = tl.broadcast_to(r53_value, [$(1)])
    tl.store($(vlinalg_vector_norm_26_ptr) + r53_z, r53_value)
  }

def original53Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original53.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original53,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original53Execution

def original54 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_27_ptr : RegionName := "vto_copy_27"
  triton {
    r54_z = tl.arange($(512))
    r54_value = tl.load($(input0_ptr) + (r54_z + $(13824)), dtype=tl.bfloat16)
    r54_value = r54_value.to(tl.float32)
    r54_value = tl.broadcast_to(r54_value, [$(512)])
    tl.store($(vto_copy_27_ptr) + r54_z, r54_value)
  }

def original54Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original54.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original54Execution

def original55 : ComputeKernel :=
  let vto_copy_27_ptr : RegionName := "vto_copy_27"
  let vlinalg_vector_norm_27_ptr : RegionName := "vlinalg_vector_norm_27"
  triton {
    r55_z = tl.arange($(1))
    r55_lane = tl.arange($(512))
    r55_value = tl.sqrt(tl.sum(tl.load($(vto_copy_27_ptr) + r55_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_27_ptr) + r55_lane[None, :], dtype=tl.float32), axis=1))
    r55_value = r55_value.to(tl.float32)
    r55_value = tl.broadcast_to(r55_value, [$(1)])
    tl.store($(vlinalg_vector_norm_27_ptr) + r55_z, r55_value)
  }

def original55Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original55.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original55Execution

def original56 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_28_ptr : RegionName := "vto_copy_28"
  triton {
    r56_z = tl.arange($(512))
    r56_value = tl.load($(input0_ptr) + (r56_z + $(14336)), dtype=tl.bfloat16)
    r56_value = r56_value.to(tl.float32)
    r56_value = tl.broadcast_to(r56_value, [$(512)])
    tl.store($(vto_copy_28_ptr) + r56_z, r56_value)
  }

def original56Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original56.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original56,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original56Execution

def original57 : ComputeKernel :=
  let vto_copy_28_ptr : RegionName := "vto_copy_28"
  let vlinalg_vector_norm_28_ptr : RegionName := "vlinalg_vector_norm_28"
  triton {
    r57_z = tl.arange($(1))
    r57_lane = tl.arange($(512))
    r57_value = tl.sqrt(tl.sum(tl.load($(vto_copy_28_ptr) + r57_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_28_ptr) + r57_lane[None, :], dtype=tl.float32), axis=1))
    r57_value = r57_value.to(tl.float32)
    r57_value = tl.broadcast_to(r57_value, [$(1)])
    tl.store($(vlinalg_vector_norm_28_ptr) + r57_z, r57_value)
  }

def original57Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original57.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original57,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original57Execution

def original58 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_29_ptr : RegionName := "vto_copy_29"
  triton {
    r58_z = tl.arange($(512))
    r58_value = tl.load($(input0_ptr) + (r58_z + $(14848)), dtype=tl.bfloat16)
    r58_value = r58_value.to(tl.float32)
    r58_value = tl.broadcast_to(r58_value, [$(512)])
    tl.store($(vto_copy_29_ptr) + r58_z, r58_value)
  }

def original58Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original58.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original58,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original58Execution

def original59 : ComputeKernel :=
  let vto_copy_29_ptr : RegionName := "vto_copy_29"
  let vlinalg_vector_norm_29_ptr : RegionName := "vlinalg_vector_norm_29"
  triton {
    r59_z = tl.arange($(1))
    r59_lane = tl.arange($(512))
    r59_value = tl.sqrt(tl.sum(tl.load($(vto_copy_29_ptr) + r59_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_29_ptr) + r59_lane[None, :], dtype=tl.float32), axis=1))
    r59_value = r59_value.to(tl.float32)
    r59_value = tl.broadcast_to(r59_value, [$(1)])
    tl.store($(vlinalg_vector_norm_29_ptr) + r59_z, r59_value)
  }

def original59Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original59.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original59,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original59Execution

def original60 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_30_ptr : RegionName := "vto_copy_30"
  triton {
    r60_z = tl.arange($(512))
    r60_value = tl.load($(input0_ptr) + (r60_z + $(15360)), dtype=tl.bfloat16)
    r60_value = r60_value.to(tl.float32)
    r60_value = tl.broadcast_to(r60_value, [$(512)])
    tl.store($(vto_copy_30_ptr) + r60_z, r60_value)
  }

def original60Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original60.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original60Execution

def original61 : ComputeKernel :=
  let vto_copy_30_ptr : RegionName := "vto_copy_30"
  let vlinalg_vector_norm_30_ptr : RegionName := "vlinalg_vector_norm_30"
  triton {
    r61_z = tl.arange($(1))
    r61_lane = tl.arange($(512))
    r61_value = tl.sqrt(tl.sum(tl.load($(vto_copy_30_ptr) + r61_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_30_ptr) + r61_lane[None, :], dtype=tl.float32), axis=1))
    r61_value = r61_value.to(tl.float32)
    r61_value = tl.broadcast_to(r61_value, [$(1)])
    tl.store($(vlinalg_vector_norm_30_ptr) + r61_z, r61_value)
  }

def original61Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original61.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original61Execution

def original62 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_31_ptr : RegionName := "vto_copy_31"
  triton {
    r62_z = tl.arange($(512))
    r62_value = tl.load($(input0_ptr) + (r62_z + $(15872)), dtype=tl.bfloat16)
    r62_value = r62_value.to(tl.float32)
    r62_value = tl.broadcast_to(r62_value, [$(512)])
    tl.store($(vto_copy_31_ptr) + r62_z, r62_value)
  }

def original62Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original62.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original62,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original62Execution

def original63 : ComputeKernel :=
  let vto_copy_31_ptr : RegionName := "vto_copy_31"
  let vlinalg_vector_norm_31_ptr : RegionName := "vlinalg_vector_norm_31"
  triton {
    r63_z = tl.arange($(1))
    r63_lane = tl.arange($(512))
    r63_value = tl.sqrt(tl.sum(tl.load($(vto_copy_31_ptr) + r63_lane[None, :], dtype=tl.float32) * tl.load($(vto_copy_31_ptr) + r63_lane[None, :], dtype=tl.float32), axis=1))
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(1)])
    tl.store($(vlinalg_vector_norm_31_ptr) + r63_z, r63_value)
  }

def original63Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original63.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original63Execution

def original64 : ComputeKernel :=
  let vlinalg_vector_norm_ptr : RegionName := "vlinalg_vector_norm"
  let vlinalg_vector_norm_1_ptr : RegionName := "vlinalg_vector_norm_1"
  let vlinalg_vector_norm_2_ptr : RegionName := "vlinalg_vector_norm_2"
  let vlinalg_vector_norm_3_ptr : RegionName := "vlinalg_vector_norm_3"
  let vlinalg_vector_norm_4_ptr : RegionName := "vlinalg_vector_norm_4"
  let vlinalg_vector_norm_5_ptr : RegionName := "vlinalg_vector_norm_5"
  let vlinalg_vector_norm_6_ptr : RegionName := "vlinalg_vector_norm_6"
  let vlinalg_vector_norm_7_ptr : RegionName := "vlinalg_vector_norm_7"
  let vlinalg_vector_norm_8_ptr : RegionName := "vlinalg_vector_norm_8"
  let vlinalg_vector_norm_9_ptr : RegionName := "vlinalg_vector_norm_9"
  let vlinalg_vector_norm_10_ptr : RegionName := "vlinalg_vector_norm_10"
  let vlinalg_vector_norm_11_ptr : RegionName := "vlinalg_vector_norm_11"
  let vlinalg_vector_norm_12_ptr : RegionName := "vlinalg_vector_norm_12"
  let vlinalg_vector_norm_13_ptr : RegionName := "vlinalg_vector_norm_13"
  let vlinalg_vector_norm_14_ptr : RegionName := "vlinalg_vector_norm_14"
  let vlinalg_vector_norm_15_ptr : RegionName := "vlinalg_vector_norm_15"
  let vlinalg_vector_norm_16_ptr : RegionName := "vlinalg_vector_norm_16"
  let vlinalg_vector_norm_17_ptr : RegionName := "vlinalg_vector_norm_17"
  let vlinalg_vector_norm_18_ptr : RegionName := "vlinalg_vector_norm_18"
  let vlinalg_vector_norm_19_ptr : RegionName := "vlinalg_vector_norm_19"
  let vlinalg_vector_norm_20_ptr : RegionName := "vlinalg_vector_norm_20"
  let vlinalg_vector_norm_21_ptr : RegionName := "vlinalg_vector_norm_21"
  let vlinalg_vector_norm_22_ptr : RegionName := "vlinalg_vector_norm_22"
  let vlinalg_vector_norm_23_ptr : RegionName := "vlinalg_vector_norm_23"
  let vlinalg_vector_norm_24_ptr : RegionName := "vlinalg_vector_norm_24"
  let vlinalg_vector_norm_25_ptr : RegionName := "vlinalg_vector_norm_25"
  let vlinalg_vector_norm_26_ptr : RegionName := "vlinalg_vector_norm_26"
  let vlinalg_vector_norm_27_ptr : RegionName := "vlinalg_vector_norm_27"
  let vlinalg_vector_norm_28_ptr : RegionName := "vlinalg_vector_norm_28"
  let vlinalg_vector_norm_29_ptr : RegionName := "vlinalg_vector_norm_29"
  let vlinalg_vector_norm_30_ptr : RegionName := "vlinalg_vector_norm_30"
  let vlinalg_vector_norm_31_ptr : RegionName := "vlinalg_vector_norm_31"
  let vstack_ptr : RegionName := "vstack"
  triton {
    r64_z = tl.arange($(32))
    r64_value = tl.where(r64_z < $(1), tl.load($(vlinalg_vector_norm_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(2), tl.load($(vlinalg_vector_norm_1_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(3), tl.load($(vlinalg_vector_norm_2_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(4), tl.load($(vlinalg_vector_norm_3_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(5), tl.load($(vlinalg_vector_norm_4_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(6), tl.load($(vlinalg_vector_norm_5_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(7), tl.load($(vlinalg_vector_norm_6_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(8), tl.load($(vlinalg_vector_norm_7_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(9), tl.load($(vlinalg_vector_norm_8_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(10), tl.load($(vlinalg_vector_norm_9_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(11), tl.load($(vlinalg_vector_norm_10_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(12), tl.load($(vlinalg_vector_norm_11_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(13), tl.load($(vlinalg_vector_norm_12_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(14), tl.load($(vlinalg_vector_norm_13_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(15), tl.load($(vlinalg_vector_norm_14_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(16), tl.load($(vlinalg_vector_norm_15_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(17), tl.load($(vlinalg_vector_norm_16_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(18), tl.load($(vlinalg_vector_norm_17_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(19), tl.load($(vlinalg_vector_norm_18_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(20), tl.load($(vlinalg_vector_norm_19_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(21), tl.load($(vlinalg_vector_norm_20_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(22), tl.load($(vlinalg_vector_norm_21_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(23), tl.load($(vlinalg_vector_norm_22_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(24), tl.load($(vlinalg_vector_norm_23_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(25), tl.load($(vlinalg_vector_norm_24_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(26), tl.load($(vlinalg_vector_norm_25_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(27), tl.load($(vlinalg_vector_norm_26_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(28), tl.load($(vlinalg_vector_norm_27_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(29), tl.load($(vlinalg_vector_norm_28_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(30), tl.load($(vlinalg_vector_norm_29_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(31), tl.load($(vlinalg_vector_norm_30_ptr) + $(0), dtype=tl.float32), tl.load($(vlinalg_vector_norm_31_ptr) + $(0), dtype=tl.float32))))))))))))))))))))))))))))))))
    r64_value = r64_value.to(tl.float32)
    r64_value = tl.broadcast_to(r64_value, [$(32)])
    tl.store($(vstack_ptr) + r64_z, r64_value)
  }

def original64Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original64.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original64,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original64Execution

def original65 : ComputeKernel :=
  let vstack_ptr : RegionName := "vstack"
  let vto_copy_32_ptr : RegionName := "vto_copy_32"
  triton {
    r65_z = tl.arange($(32))
    r65_value = tl.load($(vstack_ptr) + r65_z, dtype=tl.float32)
    r65_value = r65_value.to(tl.float64)
    r65_value = tl.broadcast_to(r65_value, [$(32)])
    tl.store($(vto_copy_32_ptr) + r65_z, r65_value)
  }

def original65Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original65.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original65Execution

def original66 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vto_copy_32_ptr : RegionName := "vto_copy_32"
  triton {
    z = tl.arange($(32))
    value = tl.load($(vto_copy_32_ptr) + z, dtype=tl.float64)
    value = tl.broadcast_to(value, [$(32)])
    tl.store($(out_ptr) + z, value)
  }

def original66Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) original66.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [original66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean original66Execution

theorem original_stages : originalSource.surfaceBody =
    (original0).surfaceBody ++ ((original1).surfaceBody ++ ((original2).surfaceBody ++ ((original3).surfaceBody ++ ((original4).surfaceBody ++ ((original5).surfaceBody ++ ((original6).surfaceBody ++ ((original7).surfaceBody ++ ((original8).surfaceBody ++ ((original9).surfaceBody ++ ((original10).surfaceBody ++ ((original11).surfaceBody ++ ((original12).surfaceBody ++ ((original13).surfaceBody ++ ((original14).surfaceBody ++ ((original15).surfaceBody ++ ((original16).surfaceBody ++ ((original17).surfaceBody ++ ((original18).surfaceBody ++ ((original19).surfaceBody ++ ((original20).surfaceBody ++ ((original21).surfaceBody ++ ((original22).surfaceBody ++ ((original23).surfaceBody ++ ((original24).surfaceBody ++ ((original25).surfaceBody ++ ((original26).surfaceBody ++ ((original27).surfaceBody ++ ((original28).surfaceBody ++ ((original29).surfaceBody ++ ((original30).surfaceBody ++ ((original31).surfaceBody ++ ((original32).surfaceBody ++ ((original33).surfaceBody ++ ((original34).surfaceBody ++ ((original35).surfaceBody ++ ((original36).surfaceBody ++ ((original37).surfaceBody ++ ((original38).surfaceBody ++ ((original39).surfaceBody ++ ((original40).surfaceBody ++ ((original41).surfaceBody ++ ((original42).surfaceBody ++ ((original43).surfaceBody ++ ((original44).surfaceBody ++ ((original45).surfaceBody ++ ((original46).surfaceBody ++ ((original47).surfaceBody ++ ((original48).surfaceBody ++ ((original49).surfaceBody ++ ((original50).surfaceBody ++ ((original51).surfaceBody ++ ((original52).surfaceBody ++ ((original53).surfaceBody ++ ((original54).surfaceBody ++ ((original55).surfaceBody ++ ((original56).surfaceBody ++ ((original57).surfaceBody ++ ((original58).surfaceBody ++ ((original59).surfaceBody ++ ((original60).surfaceBody ++ ((original61).surfaceBody ++ ((original62).surfaceBody ++ ((original63).surfaceBody ++ ((original64).surfaceBody ++ ((original65).surfaceBody ++ ((original66).surfaceBody)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by rfl
#axiomsClean original_stages

def candidateSource : ComputeKernel := VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.Kernels.candidate

def candidate0 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r0_z = tl.arange($(512))
    r0_value = tl.load($(input0_ptr) + r0_z, dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(512)])
    tl.store($(candidate_vto_copy_ptr) + r0_z, r0_value)
  }

def candidate0Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate0.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate0Execution

def candidate1 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r1_z = tl.arange($(512))
    r1_value = tl.load($(input0_ptr) + (r1_z + $(512)), dtype=tl.bfloat16)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(512)])
    tl.store($(candidate_vto_copy_1_ptr) + r1_z, r1_value)
  }

def candidate1Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate1.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate1Execution

def candidate2 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r2_z = tl.arange($(512))
    r2_value = tl.load($(input0_ptr) + (r2_z + $(1024)), dtype=tl.bfloat16)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(512)])
    tl.store($(candidate_vto_copy_2_ptr) + r2_z, r2_value)
  }

def candidate2Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate2.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate2Execution

def candidate3 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r3_z = tl.arange($(512))
    r3_value = tl.load($(input0_ptr) + (r3_z + $(1536)), dtype=tl.bfloat16)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(512)])
    tl.store($(candidate_vto_copy_3_ptr) + r3_z, r3_value)
  }

def candidate3Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate3.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate3Execution

def candidate4 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    r4_z = tl.arange($(512))
    r4_value = tl.load($(input0_ptr) + (r4_z + $(2048)), dtype=tl.bfloat16)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(512)])
    tl.store($(candidate_vto_copy_4_ptr) + r4_z, r4_value)
  }

def candidate4Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate4.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate4Execution

def candidate5 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r5_z = tl.arange($(512))
    r5_value = tl.load($(input0_ptr) + (r5_z + $(2560)), dtype=tl.bfloat16)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(512)])
    tl.store($(candidate_vto_copy_5_ptr) + r5_z, r5_value)
  }

def candidate5Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate5.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate5Execution

def candidate6 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r6_z = tl.arange($(512))
    r6_value = tl.load($(input0_ptr) + (r6_z + $(3072)), dtype=tl.bfloat16)
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(512)])
    tl.store($(candidate_vto_copy_6_ptr) + r6_z, r6_value)
  }

def candidate6Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate6.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate6Execution

def candidate7 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  triton {
    r7_z = tl.arange($(512))
    r7_value = tl.load($(input0_ptr) + (r7_z + $(3584)), dtype=tl.bfloat16)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(512)])
    tl.store($(candidate_vto_copy_7_ptr) + r7_z, r7_value)
  }

def candidate7Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate7.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate7Execution

def candidate8 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  triton {
    r8_z = tl.arange($(512))
    r8_value = tl.load($(input0_ptr) + (r8_z + $(4096)), dtype=tl.bfloat16)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(512)])
    tl.store($(candidate_vto_copy_8_ptr) + r8_z, r8_value)
  }

def candidate8Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate8.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate8Execution

def candidate9 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_9_ptr : RegionName := "candidate_vto_copy_9"
  triton {
    r9_z = tl.arange($(512))
    r9_value = tl.load($(input0_ptr) + (r9_z + $(4608)), dtype=tl.bfloat16)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(512)])
    tl.store($(candidate_vto_copy_9_ptr) + r9_z, r9_value)
  }

def candidate9Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate9.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate9Execution

def candidate10 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  triton {
    r10_z = tl.arange($(512))
    r10_value = tl.load($(input0_ptr) + (r10_z + $(5120)), dtype=tl.bfloat16)
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(512)])
    tl.store($(candidate_vto_copy_10_ptr) + r10_z, r10_value)
  }

def candidate10Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate10.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate10Execution

def candidate11 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_11_ptr : RegionName := "candidate_vto_copy_11"
  triton {
    r11_z = tl.arange($(512))
    r11_value = tl.load($(input0_ptr) + (r11_z + $(5632)), dtype=tl.bfloat16)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(512)])
    tl.store($(candidate_vto_copy_11_ptr) + r11_z, r11_value)
  }

def candidate11Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate11.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate11Execution

def candidate12 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_12_ptr : RegionName := "candidate_vto_copy_12"
  triton {
    r12_z = tl.arange($(512))
    r12_value = tl.load($(input0_ptr) + (r12_z + $(6144)), dtype=tl.bfloat16)
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(512)])
    tl.store($(candidate_vto_copy_12_ptr) + r12_z, r12_value)
  }

def candidate12Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate12.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate12Execution

def candidate13 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_13_ptr : RegionName := "candidate_vto_copy_13"
  triton {
    r13_z = tl.arange($(512))
    r13_value = tl.load($(input0_ptr) + (r13_z + $(6656)), dtype=tl.bfloat16)
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(512)])
    tl.store($(candidate_vto_copy_13_ptr) + r13_z, r13_value)
  }

def candidate13Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate13.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate13,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate13Execution

def candidate14 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_14_ptr : RegionName := "candidate_vto_copy_14"
  triton {
    r14_z = tl.arange($(512))
    r14_value = tl.load($(input0_ptr) + (r14_z + $(7168)), dtype=tl.bfloat16)
    r14_value = r14_value.to(tl.float32)
    r14_value = tl.broadcast_to(r14_value, [$(512)])
    tl.store($(candidate_vto_copy_14_ptr) + r14_z, r14_value)
  }

def candidate14Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate14.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate14,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate14Execution

def candidate15 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_15_ptr : RegionName := "candidate_vto_copy_15"
  triton {
    r15_z = tl.arange($(512))
    r15_value = tl.load($(input0_ptr) + (r15_z + $(7680)), dtype=tl.bfloat16)
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(512)])
    tl.store($(candidate_vto_copy_15_ptr) + r15_z, r15_value)
  }

def candidate15Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate15.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate15,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate15Execution

def candidate16 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_16_ptr : RegionName := "candidate_vto_copy_16"
  triton {
    r16_z = tl.arange($(512))
    r16_value = tl.load($(input0_ptr) + (r16_z + $(8192)), dtype=tl.bfloat16)
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(512)])
    tl.store($(candidate_vto_copy_16_ptr) + r16_z, r16_value)
  }

def candidate16Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate16.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate16,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate16Execution

def candidate17 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_17_ptr : RegionName := "candidate_vto_copy_17"
  triton {
    r17_z = tl.arange($(512))
    r17_value = tl.load($(input0_ptr) + (r17_z + $(8704)), dtype=tl.bfloat16)
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(512)])
    tl.store($(candidate_vto_copy_17_ptr) + r17_z, r17_value)
  }

def candidate17Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate17.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate17,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate17Execution

def candidate18 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  triton {
    r18_z = tl.arange($(512))
    r18_value = tl.load($(input0_ptr) + (r18_z + $(9216)), dtype=tl.bfloat16)
    r18_value = r18_value.to(tl.float32)
    r18_value = tl.broadcast_to(r18_value, [$(512)])
    tl.store($(candidate_vto_copy_18_ptr) + r18_z, r18_value)
  }

def candidate18Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate18.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate18,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate18Execution

def candidate19 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_19_ptr : RegionName := "candidate_vto_copy_19"
  triton {
    r19_z = tl.arange($(512))
    r19_value = tl.load($(input0_ptr) + (r19_z + $(9728)), dtype=tl.bfloat16)
    r19_value = r19_value.to(tl.float32)
    r19_value = tl.broadcast_to(r19_value, [$(512)])
    tl.store($(candidate_vto_copy_19_ptr) + r19_z, r19_value)
  }

def candidate19Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate19.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate19,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate19Execution

def candidate20 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  triton {
    r20_z = tl.arange($(512))
    r20_value = tl.load($(input0_ptr) + (r20_z + $(10240)), dtype=tl.bfloat16)
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(512)])
    tl.store($(candidate_vto_copy_20_ptr) + r20_z, r20_value)
  }

def candidate20Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate20.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate20,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate20Execution

def candidate21 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  triton {
    r21_z = tl.arange($(512))
    r21_value = tl.load($(input0_ptr) + (r21_z + $(10752)), dtype=tl.bfloat16)
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(512)])
    tl.store($(candidate_vto_copy_21_ptr) + r21_z, r21_value)
  }

def candidate21Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate21.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate21,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate21Execution

def candidate22 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  triton {
    r22_z = tl.arange($(512))
    r22_value = tl.load($(input0_ptr) + (r22_z + $(11264)), dtype=tl.bfloat16)
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(512)])
    tl.store($(candidate_vto_copy_22_ptr) + r22_z, r22_value)
  }

def candidate22Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate22.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate22,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate22Execution

def candidate23 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  triton {
    r23_z = tl.arange($(512))
    r23_value = tl.load($(input0_ptr) + (r23_z + $(11776)), dtype=tl.bfloat16)
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(512)])
    tl.store($(candidate_vto_copy_23_ptr) + r23_z, r23_value)
  }

def candidate23Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate23.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate23,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate23Execution

def candidate24 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  triton {
    r24_z = tl.arange($(512))
    r24_value = tl.load($(input0_ptr) + (r24_z + $(12288)), dtype=tl.bfloat16)
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(512)])
    tl.store($(candidate_vto_copy_24_ptr) + r24_z, r24_value)
  }

def candidate24Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate24.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate24,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate24Execution

def candidate25 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_25_ptr : RegionName := "candidate_vto_copy_25"
  triton {
    r25_z = tl.arange($(512))
    r25_value = tl.load($(input0_ptr) + (r25_z + $(12800)), dtype=tl.bfloat16)
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(512)])
    tl.store($(candidate_vto_copy_25_ptr) + r25_z, r25_value)
  }

def candidate25Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate25.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate25,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate25Execution

def candidate26 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_26_ptr : RegionName := "candidate_vto_copy_26"
  triton {
    r26_z = tl.arange($(512))
    r26_value = tl.load($(input0_ptr) + (r26_z + $(13312)), dtype=tl.bfloat16)
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(512)])
    tl.store($(candidate_vto_copy_26_ptr) + r26_z, r26_value)
  }

def candidate26Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate26.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate26,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate26Execution

def candidate27 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  triton {
    r27_z = tl.arange($(512))
    r27_value = tl.load($(input0_ptr) + (r27_z + $(13824)), dtype=tl.bfloat16)
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(512)])
    tl.store($(candidate_vto_copy_27_ptr) + r27_z, r27_value)
  }

def candidate27Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate27.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate27,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate27Execution

def candidate28 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  triton {
    r28_z = tl.arange($(512))
    r28_value = tl.load($(input0_ptr) + (r28_z + $(14336)), dtype=tl.bfloat16)
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(512)])
    tl.store($(candidate_vto_copy_28_ptr) + r28_z, r28_value)
  }

def candidate28Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate28.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate28,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate28Execution

def candidate29 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_29_ptr : RegionName := "candidate_vto_copy_29"
  triton {
    r29_z = tl.arange($(512))
    r29_value = tl.load($(input0_ptr) + (r29_z + $(14848)), dtype=tl.bfloat16)
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(512)])
    tl.store($(candidate_vto_copy_29_ptr) + r29_z, r29_value)
  }

def candidate29Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate29.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate29,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate29Execution

def candidate30 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_30_ptr : RegionName := "candidate_vto_copy_30"
  triton {
    r30_z = tl.arange($(512))
    r30_value = tl.load($(input0_ptr) + (r30_z + $(15360)), dtype=tl.bfloat16)
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(512)])
    tl.store($(candidate_vto_copy_30_ptr) + r30_z, r30_value)
  }

def candidate30Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate30.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate30,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate30Execution

def candidate31 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_31_ptr : RegionName := "candidate_vto_copy_31"
  triton {
    r31_z = tl.arange($(512))
    r31_value = tl.load($(input0_ptr) + (r31_z + $(15872)), dtype=tl.bfloat16)
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(512)])
    tl.store($(candidate_vto_copy_31_ptr) + r31_z, r31_value)
  }

def candidate31Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate31.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate31,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate31Execution

def candidate32 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vlinalg_vector_norm_ptr : RegionName := "candidate_vlinalg_vector_norm"
  triton {
    r32_z = tl.arange($(1))
    r32_lane = tl.arange($(512))
    r32_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_ptr) + r32_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + r32_lane[None, :], dtype=tl.float32), axis=1))
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_ptr) + r32_z, r32_value)
  }

def candidate32Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate32.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate32,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate32Execution

def candidate33 : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vlinalg_vector_norm_1_ptr : RegionName := "candidate_vlinalg_vector_norm_1"
  triton {
    r33_z = tl.arange($(1))
    r33_lane = tl.arange($(512))
    r33_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_1_ptr) + r33_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_1_ptr) + r33_lane[None, :], dtype=tl.float32), axis=1))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_1_ptr) + r33_z, r33_value)
  }

def candidate33Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate33.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate33,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate33Execution

def candidate34 : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vlinalg_vector_norm_2_ptr : RegionName := "candidate_vlinalg_vector_norm_2"
  triton {
    r34_z = tl.arange($(1))
    r34_lane = tl.arange($(512))
    r34_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_2_ptr) + r34_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_2_ptr) + r34_lane[None, :], dtype=tl.float32), axis=1))
    r34_value = r34_value.to(tl.float32)
    r34_value = tl.broadcast_to(r34_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_2_ptr) + r34_z, r34_value)
  }

def candidate34Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate34.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate34,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate34Execution

def candidate35 : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vlinalg_vector_norm_3_ptr : RegionName := "candidate_vlinalg_vector_norm_3"
  triton {
    r35_z = tl.arange($(1))
    r35_lane = tl.arange($(512))
    r35_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_3_ptr) + r35_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_3_ptr) + r35_lane[None, :], dtype=tl.float32), axis=1))
    r35_value = r35_value.to(tl.float32)
    r35_value = tl.broadcast_to(r35_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_3_ptr) + r35_z, r35_value)
  }

def candidate35Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate35.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate35,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate35Execution

def candidate36 : ComputeKernel :=
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  let candidate_vlinalg_vector_norm_4_ptr : RegionName := "candidate_vlinalg_vector_norm_4"
  triton {
    r36_z = tl.arange($(1))
    r36_lane = tl.arange($(512))
    r36_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_4_ptr) + r36_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_4_ptr) + r36_lane[None, :], dtype=tl.float32), axis=1))
    r36_value = r36_value.to(tl.float32)
    r36_value = tl.broadcast_to(r36_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_4_ptr) + r36_z, r36_value)
  }

def candidate36Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate36.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate36,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate36Execution

def candidate37 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vlinalg_vector_norm_5_ptr : RegionName := "candidate_vlinalg_vector_norm_5"
  triton {
    r37_z = tl.arange($(1))
    r37_lane = tl.arange($(512))
    r37_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_5_ptr) + r37_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_5_ptr) + r37_lane[None, :], dtype=tl.float32), axis=1))
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_5_ptr) + r37_z, r37_value)
  }

def candidate37Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate37.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate37,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate37Execution

def candidate38 : ComputeKernel :=
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vlinalg_vector_norm_6_ptr : RegionName := "candidate_vlinalg_vector_norm_6"
  triton {
    r38_z = tl.arange($(1))
    r38_lane = tl.arange($(512))
    r38_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_6_ptr) + r38_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_6_ptr) + r38_lane[None, :], dtype=tl.float32), axis=1))
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_6_ptr) + r38_z, r38_value)
  }

def candidate38Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate38.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate38,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate38Execution

def candidate39 : ComputeKernel :=
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vlinalg_vector_norm_7_ptr : RegionName := "candidate_vlinalg_vector_norm_7"
  triton {
    r39_z = tl.arange($(1))
    r39_lane = tl.arange($(512))
    r39_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_7_ptr) + r39_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_7_ptr) + r39_lane[None, :], dtype=tl.float32), axis=1))
    r39_value = r39_value.to(tl.float32)
    r39_value = tl.broadcast_to(r39_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_7_ptr) + r39_z, r39_value)
  }

def candidate39Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate39.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate39,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate39Execution

def candidate40 : ComputeKernel :=
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  let candidate_vlinalg_vector_norm_8_ptr : RegionName := "candidate_vlinalg_vector_norm_8"
  triton {
    r40_z = tl.arange($(1))
    r40_lane = tl.arange($(512))
    r40_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_8_ptr) + r40_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_8_ptr) + r40_lane[None, :], dtype=tl.float32), axis=1))
    r40_value = r40_value.to(tl.float32)
    r40_value = tl.broadcast_to(r40_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_8_ptr) + r40_z, r40_value)
  }

def candidate40Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate40.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate40,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate40Execution

def candidate41 : ComputeKernel :=
  let candidate_vto_copy_9_ptr : RegionName := "candidate_vto_copy_9"
  let candidate_vlinalg_vector_norm_9_ptr : RegionName := "candidate_vlinalg_vector_norm_9"
  triton {
    r41_z = tl.arange($(1))
    r41_lane = tl.arange($(512))
    r41_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_9_ptr) + r41_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_9_ptr) + r41_lane[None, :], dtype=tl.float32), axis=1))
    r41_value = r41_value.to(tl.float32)
    r41_value = tl.broadcast_to(r41_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_9_ptr) + r41_z, r41_value)
  }

def candidate41Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate41.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate41,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate41Execution

def candidate42 : ComputeKernel :=
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  let candidate_vlinalg_vector_norm_10_ptr : RegionName := "candidate_vlinalg_vector_norm_10"
  triton {
    r42_z = tl.arange($(1))
    r42_lane = tl.arange($(512))
    r42_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_10_ptr) + r42_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_10_ptr) + r42_lane[None, :], dtype=tl.float32), axis=1))
    r42_value = r42_value.to(tl.float32)
    r42_value = tl.broadcast_to(r42_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_10_ptr) + r42_z, r42_value)
  }

def candidate42Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate42.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate42,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate42Execution

def candidate43 : ComputeKernel :=
  let candidate_vto_copy_11_ptr : RegionName := "candidate_vto_copy_11"
  let candidate_vlinalg_vector_norm_11_ptr : RegionName := "candidate_vlinalg_vector_norm_11"
  triton {
    r43_z = tl.arange($(1))
    r43_lane = tl.arange($(512))
    r43_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_11_ptr) + r43_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_11_ptr) + r43_lane[None, :], dtype=tl.float32), axis=1))
    r43_value = r43_value.to(tl.float32)
    r43_value = tl.broadcast_to(r43_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_11_ptr) + r43_z, r43_value)
  }

def candidate43Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate43.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate43,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate43Execution

def candidate44 : ComputeKernel :=
  let candidate_vto_copy_12_ptr : RegionName := "candidate_vto_copy_12"
  let candidate_vlinalg_vector_norm_12_ptr : RegionName := "candidate_vlinalg_vector_norm_12"
  triton {
    r44_z = tl.arange($(1))
    r44_lane = tl.arange($(512))
    r44_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_12_ptr) + r44_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_12_ptr) + r44_lane[None, :], dtype=tl.float32), axis=1))
    r44_value = r44_value.to(tl.float32)
    r44_value = tl.broadcast_to(r44_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_12_ptr) + r44_z, r44_value)
  }

def candidate44Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate44.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate44,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate44Execution

def candidate45 : ComputeKernel :=
  let candidate_vto_copy_13_ptr : RegionName := "candidate_vto_copy_13"
  let candidate_vlinalg_vector_norm_13_ptr : RegionName := "candidate_vlinalg_vector_norm_13"
  triton {
    r45_z = tl.arange($(1))
    r45_lane = tl.arange($(512))
    r45_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_13_ptr) + r45_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_13_ptr) + r45_lane[None, :], dtype=tl.float32), axis=1))
    r45_value = r45_value.to(tl.float32)
    r45_value = tl.broadcast_to(r45_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_13_ptr) + r45_z, r45_value)
  }

def candidate45Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate45.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate45,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate45Execution

def candidate46 : ComputeKernel :=
  let candidate_vto_copy_14_ptr : RegionName := "candidate_vto_copy_14"
  let candidate_vlinalg_vector_norm_14_ptr : RegionName := "candidate_vlinalg_vector_norm_14"
  triton {
    r46_z = tl.arange($(1))
    r46_lane = tl.arange($(512))
    r46_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_14_ptr) + r46_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_14_ptr) + r46_lane[None, :], dtype=tl.float32), axis=1))
    r46_value = r46_value.to(tl.float32)
    r46_value = tl.broadcast_to(r46_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_14_ptr) + r46_z, r46_value)
  }

def candidate46Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate46.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate46,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate46Execution

def candidate47 : ComputeKernel :=
  let candidate_vto_copy_15_ptr : RegionName := "candidate_vto_copy_15"
  let candidate_vlinalg_vector_norm_15_ptr : RegionName := "candidate_vlinalg_vector_norm_15"
  triton {
    r47_z = tl.arange($(1))
    r47_lane = tl.arange($(512))
    r47_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_15_ptr) + r47_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_15_ptr) + r47_lane[None, :], dtype=tl.float32), axis=1))
    r47_value = r47_value.to(tl.float32)
    r47_value = tl.broadcast_to(r47_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_15_ptr) + r47_z, r47_value)
  }

def candidate47Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate47.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate47,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate47Execution

def candidate48 : ComputeKernel :=
  let candidate_vto_copy_16_ptr : RegionName := "candidate_vto_copy_16"
  let candidate_vlinalg_vector_norm_16_ptr : RegionName := "candidate_vlinalg_vector_norm_16"
  triton {
    r48_z = tl.arange($(1))
    r48_lane = tl.arange($(512))
    r48_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_16_ptr) + r48_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_16_ptr) + r48_lane[None, :], dtype=tl.float32), axis=1))
    r48_value = r48_value.to(tl.float32)
    r48_value = tl.broadcast_to(r48_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_16_ptr) + r48_z, r48_value)
  }

def candidate48Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate48.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate48,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate48Execution

def candidate49 : ComputeKernel :=
  let candidate_vto_copy_17_ptr : RegionName := "candidate_vto_copy_17"
  let candidate_vlinalg_vector_norm_17_ptr : RegionName := "candidate_vlinalg_vector_norm_17"
  triton {
    r49_z = tl.arange($(1))
    r49_lane = tl.arange($(512))
    r49_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_17_ptr) + r49_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_17_ptr) + r49_lane[None, :], dtype=tl.float32), axis=1))
    r49_value = r49_value.to(tl.float32)
    r49_value = tl.broadcast_to(r49_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_17_ptr) + r49_z, r49_value)
  }

def candidate49Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate49.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate49,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate49Execution

def candidate50 : ComputeKernel :=
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vlinalg_vector_norm_18_ptr : RegionName := "candidate_vlinalg_vector_norm_18"
  triton {
    r50_z = tl.arange($(1))
    r50_lane = tl.arange($(512))
    r50_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_18_ptr) + r50_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_18_ptr) + r50_lane[None, :], dtype=tl.float32), axis=1))
    r50_value = r50_value.to(tl.float32)
    r50_value = tl.broadcast_to(r50_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_18_ptr) + r50_z, r50_value)
  }

def candidate50Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate50.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate50,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate50Execution

def candidate51 : ComputeKernel :=
  let candidate_vto_copy_19_ptr : RegionName := "candidate_vto_copy_19"
  let candidate_vlinalg_vector_norm_19_ptr : RegionName := "candidate_vlinalg_vector_norm_19"
  triton {
    r51_z = tl.arange($(1))
    r51_lane = tl.arange($(512))
    r51_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_19_ptr) + r51_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_19_ptr) + r51_lane[None, :], dtype=tl.float32), axis=1))
    r51_value = r51_value.to(tl.float32)
    r51_value = tl.broadcast_to(r51_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_19_ptr) + r51_z, r51_value)
  }

def candidate51Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate51.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate51,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate51Execution

def candidate52 : ComputeKernel :=
  let candidate_vto_copy_20_ptr : RegionName := "candidate_vto_copy_20"
  let candidate_vlinalg_vector_norm_20_ptr : RegionName := "candidate_vlinalg_vector_norm_20"
  triton {
    r52_z = tl.arange($(1))
    r52_lane = tl.arange($(512))
    r52_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_20_ptr) + r52_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_20_ptr) + r52_lane[None, :], dtype=tl.float32), axis=1))
    r52_value = r52_value.to(tl.float32)
    r52_value = tl.broadcast_to(r52_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_20_ptr) + r52_z, r52_value)
  }

def candidate52Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate52.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate52,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate52Execution

def candidate53 : ComputeKernel :=
  let candidate_vto_copy_21_ptr : RegionName := "candidate_vto_copy_21"
  let candidate_vlinalg_vector_norm_21_ptr : RegionName := "candidate_vlinalg_vector_norm_21"
  triton {
    r53_z = tl.arange($(1))
    r53_lane = tl.arange($(512))
    r53_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_21_ptr) + r53_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_21_ptr) + r53_lane[None, :], dtype=tl.float32), axis=1))
    r53_value = r53_value.to(tl.float32)
    r53_value = tl.broadcast_to(r53_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_21_ptr) + r53_z, r53_value)
  }

def candidate53Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate53.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate53,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate53Execution

def candidate54 : ComputeKernel :=
  let candidate_vto_copy_22_ptr : RegionName := "candidate_vto_copy_22"
  let candidate_vlinalg_vector_norm_22_ptr : RegionName := "candidate_vlinalg_vector_norm_22"
  triton {
    r54_z = tl.arange($(1))
    r54_lane = tl.arange($(512))
    r54_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_22_ptr) + r54_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_22_ptr) + r54_lane[None, :], dtype=tl.float32), axis=1))
    r54_value = r54_value.to(tl.float32)
    r54_value = tl.broadcast_to(r54_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_22_ptr) + r54_z, r54_value)
  }

def candidate54Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate54.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate54,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate54Execution

def candidate55 : ComputeKernel :=
  let candidate_vto_copy_23_ptr : RegionName := "candidate_vto_copy_23"
  let candidate_vlinalg_vector_norm_23_ptr : RegionName := "candidate_vlinalg_vector_norm_23"
  triton {
    r55_z = tl.arange($(1))
    r55_lane = tl.arange($(512))
    r55_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_23_ptr) + r55_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_23_ptr) + r55_lane[None, :], dtype=tl.float32), axis=1))
    r55_value = r55_value.to(tl.float32)
    r55_value = tl.broadcast_to(r55_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_23_ptr) + r55_z, r55_value)
  }

def candidate55Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate55.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate55,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate55Execution

def candidate56 : ComputeKernel :=
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  let candidate_vlinalg_vector_norm_24_ptr : RegionName := "candidate_vlinalg_vector_norm_24"
  triton {
    r56_z = tl.arange($(1))
    r56_lane = tl.arange($(512))
    r56_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_24_ptr) + r56_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_24_ptr) + r56_lane[None, :], dtype=tl.float32), axis=1))
    r56_value = r56_value.to(tl.float32)
    r56_value = tl.broadcast_to(r56_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_24_ptr) + r56_z, r56_value)
  }

def candidate56Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate56.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate56,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate56Execution

def candidate57 : ComputeKernel :=
  let candidate_vto_copy_25_ptr : RegionName := "candidate_vto_copy_25"
  let candidate_vlinalg_vector_norm_25_ptr : RegionName := "candidate_vlinalg_vector_norm_25"
  triton {
    r57_z = tl.arange($(1))
    r57_lane = tl.arange($(512))
    r57_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_25_ptr) + r57_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_25_ptr) + r57_lane[None, :], dtype=tl.float32), axis=1))
    r57_value = r57_value.to(tl.float32)
    r57_value = tl.broadcast_to(r57_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_25_ptr) + r57_z, r57_value)
  }

def candidate57Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate57.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate57,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate57Execution

def candidate58 : ComputeKernel :=
  let candidate_vto_copy_26_ptr : RegionName := "candidate_vto_copy_26"
  let candidate_vlinalg_vector_norm_26_ptr : RegionName := "candidate_vlinalg_vector_norm_26"
  triton {
    r58_z = tl.arange($(1))
    r58_lane = tl.arange($(512))
    r58_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_26_ptr) + r58_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_26_ptr) + r58_lane[None, :], dtype=tl.float32), axis=1))
    r58_value = r58_value.to(tl.float32)
    r58_value = tl.broadcast_to(r58_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_26_ptr) + r58_z, r58_value)
  }

def candidate58Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate58.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate58,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate58Execution

def candidate59 : ComputeKernel :=
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  let candidate_vlinalg_vector_norm_27_ptr : RegionName := "candidate_vlinalg_vector_norm_27"
  triton {
    r59_z = tl.arange($(1))
    r59_lane = tl.arange($(512))
    r59_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_27_ptr) + r59_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_27_ptr) + r59_lane[None, :], dtype=tl.float32), axis=1))
    r59_value = r59_value.to(tl.float32)
    r59_value = tl.broadcast_to(r59_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_27_ptr) + r59_z, r59_value)
  }

def candidate59Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate59.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate59,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate59Execution

def candidate60 : ComputeKernel :=
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  let candidate_vlinalg_vector_norm_28_ptr : RegionName := "candidate_vlinalg_vector_norm_28"
  triton {
    r60_z = tl.arange($(1))
    r60_lane = tl.arange($(512))
    r60_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_28_ptr) + r60_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_28_ptr) + r60_lane[None, :], dtype=tl.float32), axis=1))
    r60_value = r60_value.to(tl.float32)
    r60_value = tl.broadcast_to(r60_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_28_ptr) + r60_z, r60_value)
  }

def candidate60Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate60.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate60,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate60Execution

def candidate61 : ComputeKernel :=
  let candidate_vto_copy_29_ptr : RegionName := "candidate_vto_copy_29"
  let candidate_vlinalg_vector_norm_29_ptr : RegionName := "candidate_vlinalg_vector_norm_29"
  triton {
    r61_z = tl.arange($(1))
    r61_lane = tl.arange($(512))
    r61_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_29_ptr) + r61_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_29_ptr) + r61_lane[None, :], dtype=tl.float32), axis=1))
    r61_value = r61_value.to(tl.float32)
    r61_value = tl.broadcast_to(r61_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_29_ptr) + r61_z, r61_value)
  }

def candidate61Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate61.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate61,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate61Execution

def candidate62 : ComputeKernel :=
  let candidate_vto_copy_30_ptr : RegionName := "candidate_vto_copy_30"
  let candidate_vlinalg_vector_norm_30_ptr : RegionName := "candidate_vlinalg_vector_norm_30"
  triton {
    r62_z = tl.arange($(1))
    r62_lane = tl.arange($(512))
    r62_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_30_ptr) + r62_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_30_ptr) + r62_lane[None, :], dtype=tl.float32), axis=1))
    r62_value = r62_value.to(tl.float32)
    r62_value = tl.broadcast_to(r62_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_30_ptr) + r62_z, r62_value)
  }

def candidate62Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate62.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate62,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate62Execution

def candidate63 : ComputeKernel :=
  let candidate_vto_copy_31_ptr : RegionName := "candidate_vto_copy_31"
  let candidate_vlinalg_vector_norm_31_ptr : RegionName := "candidate_vlinalg_vector_norm_31"
  triton {
    r63_z = tl.arange($(1))
    r63_lane = tl.arange($(512))
    r63_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_31_ptr) + r63_lane[None, :], dtype=tl.float32) * tl.load($(candidate_vto_copy_31_ptr) + r63_lane[None, :], dtype=tl.float32), axis=1))
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(1)])
    tl.store($(candidate_vlinalg_vector_norm_31_ptr) + r63_z, r63_value)
  }

def candidate63Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate63.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate63,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate63Execution

def candidate64 : ComputeKernel :=
  let candidate_vlinalg_vector_norm_ptr : RegionName := "candidate_vlinalg_vector_norm"
  let candidate_vlinalg_vector_norm_1_ptr : RegionName := "candidate_vlinalg_vector_norm_1"
  let candidate_vlinalg_vector_norm_2_ptr : RegionName := "candidate_vlinalg_vector_norm_2"
  let candidate_vlinalg_vector_norm_3_ptr : RegionName := "candidate_vlinalg_vector_norm_3"
  let candidate_vlinalg_vector_norm_4_ptr : RegionName := "candidate_vlinalg_vector_norm_4"
  let candidate_vlinalg_vector_norm_5_ptr : RegionName := "candidate_vlinalg_vector_norm_5"
  let candidate_vlinalg_vector_norm_6_ptr : RegionName := "candidate_vlinalg_vector_norm_6"
  let candidate_vlinalg_vector_norm_7_ptr : RegionName := "candidate_vlinalg_vector_norm_7"
  let candidate_vlinalg_vector_norm_8_ptr : RegionName := "candidate_vlinalg_vector_norm_8"
  let candidate_vlinalg_vector_norm_9_ptr : RegionName := "candidate_vlinalg_vector_norm_9"
  let candidate_vlinalg_vector_norm_10_ptr : RegionName := "candidate_vlinalg_vector_norm_10"
  let candidate_vlinalg_vector_norm_11_ptr : RegionName := "candidate_vlinalg_vector_norm_11"
  let candidate_vlinalg_vector_norm_12_ptr : RegionName := "candidate_vlinalg_vector_norm_12"
  let candidate_vlinalg_vector_norm_13_ptr : RegionName := "candidate_vlinalg_vector_norm_13"
  let candidate_vlinalg_vector_norm_14_ptr : RegionName := "candidate_vlinalg_vector_norm_14"
  let candidate_vlinalg_vector_norm_15_ptr : RegionName := "candidate_vlinalg_vector_norm_15"
  let candidate_vlinalg_vector_norm_16_ptr : RegionName := "candidate_vlinalg_vector_norm_16"
  let candidate_vlinalg_vector_norm_17_ptr : RegionName := "candidate_vlinalg_vector_norm_17"
  let candidate_vlinalg_vector_norm_18_ptr : RegionName := "candidate_vlinalg_vector_norm_18"
  let candidate_vlinalg_vector_norm_19_ptr : RegionName := "candidate_vlinalg_vector_norm_19"
  let candidate_vlinalg_vector_norm_20_ptr : RegionName := "candidate_vlinalg_vector_norm_20"
  let candidate_vlinalg_vector_norm_21_ptr : RegionName := "candidate_vlinalg_vector_norm_21"
  let candidate_vlinalg_vector_norm_22_ptr : RegionName := "candidate_vlinalg_vector_norm_22"
  let candidate_vlinalg_vector_norm_23_ptr : RegionName := "candidate_vlinalg_vector_norm_23"
  let candidate_vlinalg_vector_norm_24_ptr : RegionName := "candidate_vlinalg_vector_norm_24"
  let candidate_vlinalg_vector_norm_25_ptr : RegionName := "candidate_vlinalg_vector_norm_25"
  let candidate_vlinalg_vector_norm_26_ptr : RegionName := "candidate_vlinalg_vector_norm_26"
  let candidate_vlinalg_vector_norm_27_ptr : RegionName := "candidate_vlinalg_vector_norm_27"
  let candidate_vlinalg_vector_norm_28_ptr : RegionName := "candidate_vlinalg_vector_norm_28"
  let candidate_vlinalg_vector_norm_29_ptr : RegionName := "candidate_vlinalg_vector_norm_29"
  let candidate_vlinalg_vector_norm_30_ptr : RegionName := "candidate_vlinalg_vector_norm_30"
  let candidate_vlinalg_vector_norm_31_ptr : RegionName := "candidate_vlinalg_vector_norm_31"
  let candidate_vstack_ptr : RegionName := "candidate_vstack"
  triton {
    r64_z = tl.arange($(32))
    r64_value = tl.where(r64_z < $(1), tl.load($(candidate_vlinalg_vector_norm_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(2), tl.load($(candidate_vlinalg_vector_norm_1_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(3), tl.load($(candidate_vlinalg_vector_norm_2_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(4), tl.load($(candidate_vlinalg_vector_norm_3_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(5), tl.load($(candidate_vlinalg_vector_norm_4_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(6), tl.load($(candidate_vlinalg_vector_norm_5_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(7), tl.load($(candidate_vlinalg_vector_norm_6_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(8), tl.load($(candidate_vlinalg_vector_norm_7_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(9), tl.load($(candidate_vlinalg_vector_norm_8_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(10), tl.load($(candidate_vlinalg_vector_norm_9_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(11), tl.load($(candidate_vlinalg_vector_norm_10_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(12), tl.load($(candidate_vlinalg_vector_norm_11_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(13), tl.load($(candidate_vlinalg_vector_norm_12_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(14), tl.load($(candidate_vlinalg_vector_norm_13_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(15), tl.load($(candidate_vlinalg_vector_norm_14_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(16), tl.load($(candidate_vlinalg_vector_norm_15_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(17), tl.load($(candidate_vlinalg_vector_norm_16_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(18), tl.load($(candidate_vlinalg_vector_norm_17_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(19), tl.load($(candidate_vlinalg_vector_norm_18_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(20), tl.load($(candidate_vlinalg_vector_norm_19_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(21), tl.load($(candidate_vlinalg_vector_norm_20_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(22), tl.load($(candidate_vlinalg_vector_norm_21_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(23), tl.load($(candidate_vlinalg_vector_norm_22_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(24), tl.load($(candidate_vlinalg_vector_norm_23_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(25), tl.load($(candidate_vlinalg_vector_norm_24_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(26), tl.load($(candidate_vlinalg_vector_norm_25_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(27), tl.load($(candidate_vlinalg_vector_norm_26_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(28), tl.load($(candidate_vlinalg_vector_norm_27_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(29), tl.load($(candidate_vlinalg_vector_norm_28_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(30), tl.load($(candidate_vlinalg_vector_norm_29_ptr) + $(0), dtype=tl.float32), tl.where(r64_z < $(31), tl.load($(candidate_vlinalg_vector_norm_30_ptr) + $(0), dtype=tl.float32), tl.load($(candidate_vlinalg_vector_norm_31_ptr) + $(0), dtype=tl.float32))))))))))))))))))))))))))))))))
    r64_value = r64_value.to(tl.float32)
    r64_value = tl.broadcast_to(r64_value, [$(32)])
    tl.store($(candidate_vstack_ptr) + r64_z, r64_value)
  }

def candidate64Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate64.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate64,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate64Execution

def candidate65 : ComputeKernel :=
  let candidate_vstack_ptr : RegionName := "candidate_vstack"
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  triton {
    r65_z = tl.arange($(32))
    r65_value = tl.load($(candidate_vstack_ptr) + r65_z, dtype=tl.float32)
    r65_value = r65_value.to(tl.float64)
    r65_value = tl.broadcast_to(r65_value, [$(32)])
    tl.store($(candidate_vto_copy_32_ptr) + r65_z, r65_value)
  }

def candidate65Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate65.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate65,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate65Execution

def candidate66 : ComputeKernel :=
  let candidate_vto_copy_32_ptr : RegionName := "candidate_vto_copy_32"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  triton {
    r66_z = tl.arange($(32))
    r66_value = tl.load($(candidate_vto_copy_32_ptr) + ((r66_z - $(0)) % $(32)), dtype=tl.float64)
    r66_value = r66_value.to(tl.float64)
    r66_value = tl.broadcast_to(r66_value, [$(32)])
    tl.store($(candidate_vcat_ptr) + r66_z, r66_value)
  }

def candidate66Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate66.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate66,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate66Execution

def candidate67 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  triton {
    z = tl.arange($(32))
    value = tl.load($(candidate_vcat_ptr) + z, dtype=tl.float64)
    value = tl.broadcast_to(value, [$(32)])
    tl.store($(out_ptr) + z, value)
  }

def candidate67Execution {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) :
    {final : State α // run (model M) candidate67.surfaceBody initial=some final} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate67,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  rfl
#axiomsClean candidate67Execution

theorem candidate_stages : candidateSource.surfaceBody =
    (candidate0).surfaceBody ++ ((candidate1).surfaceBody ++ ((candidate2).surfaceBody ++ ((candidate3).surfaceBody ++ ((candidate4).surfaceBody ++ ((candidate5).surfaceBody ++ ((candidate6).surfaceBody ++ ((candidate7).surfaceBody ++ ((candidate8).surfaceBody ++ ((candidate9).surfaceBody ++ ((candidate10).surfaceBody ++ ((candidate11).surfaceBody ++ ((candidate12).surfaceBody ++ ((candidate13).surfaceBody ++ ((candidate14).surfaceBody ++ ((candidate15).surfaceBody ++ ((candidate16).surfaceBody ++ ((candidate17).surfaceBody ++ ((candidate18).surfaceBody ++ ((candidate19).surfaceBody ++ ((candidate20).surfaceBody ++ ((candidate21).surfaceBody ++ ((candidate22).surfaceBody ++ ((candidate23).surfaceBody ++ ((candidate24).surfaceBody ++ ((candidate25).surfaceBody ++ ((candidate26).surfaceBody ++ ((candidate27).surfaceBody ++ ((candidate28).surfaceBody ++ ((candidate29).surfaceBody ++ ((candidate30).surfaceBody ++ ((candidate31).surfaceBody ++ ((candidate32).surfaceBody ++ ((candidate33).surfaceBody ++ ((candidate34).surfaceBody ++ ((candidate35).surfaceBody ++ ((candidate36).surfaceBody ++ ((candidate37).surfaceBody ++ ((candidate38).surfaceBody ++ ((candidate39).surfaceBody ++ ((candidate40).surfaceBody ++ ((candidate41).surfaceBody ++ ((candidate42).surfaceBody ++ ((candidate43).surfaceBody ++ ((candidate44).surfaceBody ++ ((candidate45).surfaceBody ++ ((candidate46).surfaceBody ++ ((candidate47).surfaceBody ++ ((candidate48).surfaceBody ++ ((candidate49).surfaceBody ++ ((candidate50).surfaceBody ++ ((candidate51).surfaceBody ++ ((candidate52).surfaceBody ++ ((candidate53).surfaceBody ++ ((candidate54).surfaceBody ++ ((candidate55).surfaceBody ++ ((candidate56).surfaceBody ++ ((candidate57).surfaceBody ++ ((candidate58).surfaceBody ++ ((candidate59).surfaceBody ++ ((candidate60).surfaceBody ++ ((candidate61).surfaceBody ++ ((candidate62).surfaceBody ++ ((candidate63).surfaceBody ++ ((candidate64).surfaceBody ++ ((candidate65).surfaceBody ++ ((candidate66).surfaceBody ++ ((candidate67).surfaceBody))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by rfl
#axiomsClean candidate_stages

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
