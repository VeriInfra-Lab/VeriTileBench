import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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

def original0Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original0.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original0_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original0.surfaceBody s := by
  have h0 : bounds "input0"=16384 := declared_bound ⟨1,by decide +kernel⟩ "input0" rfl
  have h1 : bounds "vto_copy"=16384 := declared_bound ⟨3,by decide +kernel⟩ "vto_copy" rfl
  simp [original0,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [h0,h1]
      first
      | exact i.isLt.trans_le (by decide)

      | have hi:=i.isLt; omega

def original0Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original0.surfaceBody ["vto_copy"] s where
  finish := (original0Run rest s).val
  done := (original0Run rest s).property
  safe := original0_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"vto_copy" := by simpa using outside
    simp only [original0Run]
    exact dense_frame 512 "vto_copy" _ _ r offset (Or.inl other)

def original0Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original0.surfaceBody, ["vto_copy"], original0Execution rest⟩

#axiomsClean original0Execution

def original1 : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r1_z = tl.arange($(512))
    r1_value = (tl.load($(parameter0_ptr) + r1_z, dtype=tl.float32) * 0.99999)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(512)])
    tl.store($(vmul_ptr) + r1_z, r1_value)
  }

def original1Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original1.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original1_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original1.surfaceBody s := by
  have h0 : bounds "parameter0"=16384 := declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl
  have h1 : bounds "vmul"=16384 := declared_bound ⟨4,by decide +kernel⟩ "vmul" rfl
  simp [original1,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [h0,h1]
      first
      | exact i.isLt.trans_le (by decide)

      | have hi:=i.isLt; omega

def original1Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original1.surfaceBody ["vmul"] s where
  finish := (original1Run rest s).val
  done := (original1Run rest s).property
  safe := original1_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"vmul" := by simpa using outside
    simp only [original1Run]
    exact dense_frame 512 "vmul" _ _ r offset (Or.inl other)

def original1Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original1.surfaceBody, ["vmul"], original1Execution rest⟩

#axiomsClean original1Execution

def original2 : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vlerp_ptr : RegionName := "vlerp"
  triton {
    r2_z = tl.arange($(512))
    r2_value = (0.0 + (tl.load($(vto_copy_ptr) + r2_z, dtype=tl.float32) - 0.0) * 0.09999999999999998)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(512)])
    tl.store($(vlerp_ptr) + r2_z, r2_value)
  }

def original2Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original2.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original2_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original2.surfaceBody s := by
  have h0 : bounds "vto_copy"=16384 := declared_bound ⟨3,by decide +kernel⟩ "vto_copy" rfl
  have h1 : bounds "vlerp"=16384 := declared_bound ⟨5,by decide +kernel⟩ "vlerp" rfl
  simp [original2,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [h0,h1]
      first
      | exact i.isLt.trans_le (by decide)

      | have hi:=i.isLt; omega

def original2Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original2.surfaceBody ["vlerp"] s where
  finish := (original2Run rest s).val
  done := (original2Run rest s).property
  safe := original2_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"vlerp" := by simpa using outside
    simp only [original2Run]
    exact dense_frame 512 "vlerp" _ _ r offset (Or.inl other)

def original2Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original2.surfaceBody, ["vlerp"], original2Execution rest⟩

#axiomsClean original2Execution

def original3 : ComputeKernel :=
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r3_z = tl.arange($(512))
    r3_value = (0.0 * 0.999)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(512)])
    tl.store($(vmul_1_ptr) + r3_z, r3_value)
  }

def original3Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original3.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original3_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original3.surfaceBody s := by
  have h0 : bounds "vmul_1"=16384 := declared_bound ⟨6,by decide +kernel⟩ "vmul_1" rfl
  simp [original3,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [h0]
      first
      | exact i.isLt.trans_le (by decide)

      | have hi:=i.isLt; omega

def original3Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original3.surfaceBody ["vmul_1"] s where
  finish := (original3Run rest s).val
  done := (original3Run rest s).property
  safe := original3_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"vmul_1" := by simpa using outside
    simp only [original3Run]
    exact dense_frame 512 "vmul_1" _ _ r offset (Or.inl other)

def original3Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original3.surfaceBody, ["vmul_1"], original3Execution rest⟩

#axiomsClean original3Execution

def original4 : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vaddcmul_ptr : RegionName := "vaddcmul"
  triton {
    r4_z = tl.arange($(512))
    r4_value = (tl.load($(vmul_1_ptr) + r4_z, dtype=tl.float32) + 0.0010000000000000009 * tl.load($(vto_copy_ptr) + r4_z, dtype=tl.float32) * tl.load($(vto_copy_ptr) + r4_z, dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(512)])
    tl.store($(vaddcmul_ptr) + r4_z, r4_value)
  }

def original4Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original4.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original4_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original4.surfaceBody s := by
  have h0 : bounds "vmul_1"=16384 := declared_bound ⟨6,by decide +kernel⟩ "vmul_1" rfl
  have h1 : bounds "vto_copy"=16384 := declared_bound ⟨3,by decide +kernel⟩ "vto_copy" rfl
  have h2 : bounds "vaddcmul"=16384 := declared_bound ⟨7,by decide +kernel⟩ "vaddcmul" rfl
  simp [original4,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [h0,h1,h2]
      first
      | exact i.isLt.trans_le (by decide)

      | have hi:=i.isLt; omega

def original4Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original4.surfaceBody ["vaddcmul"] s where
  finish := (original4Run rest s).val
  done := (original4Run rest s).property
  safe := original4_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"vaddcmul" := by simpa using outside
    simp only [original4Run]
    exact dense_frame 512 "vaddcmul" _ _ r offset (Or.inl other)

def original4Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original4.surfaceBody, ["vaddcmul"], original4Execution rest⟩

#axiomsClean original4Execution

def original5 : ComputeKernel :=
  let vaddcmul_ptr : RegionName := "vaddcmul"
  let vsqrt_ptr : RegionName := "vsqrt"
  triton {
    r5_z = tl.arange($(512))
    r5_value = tl.sqrt(tl.load($(vaddcmul_ptr) + r5_z, dtype=tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(512)])
    tl.store($(vsqrt_ptr) + r5_z, r5_value)
  }

def original5Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original5.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original5_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original5.surfaceBody s := by
  have h0 : bounds "vaddcmul"=16384 := declared_bound ⟨7,by decide +kernel⟩ "vaddcmul" rfl
  have h1 : bounds "vsqrt"=16384 := declared_bound ⟨8,by decide +kernel⟩ "vsqrt" rfl
  simp [original5,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [h0,h1]
      first
      | exact i.isLt.trans_le (by decide)

      | have hi:=i.isLt; omega

def original5Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original5.surfaceBody ["vsqrt"] s where
  finish := (original5Run rest s).val
  done := (original5Run rest s).property
  safe := original5_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"vsqrt" := by simpa using outside
    simp only [original5Run]
    exact dense_frame 512 "vsqrt" _ _ r offset (Or.inl other)

def original5Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original5.surfaceBody, ["vsqrt"], original5Execution rest⟩

#axiomsClean original5Execution

def original6 : ComputeKernel :=
  let vsqrt_ptr : RegionName := "vsqrt"
  let vdiv_ptr : RegionName := "vdiv"
  triton {
    r6_z = tl.arange($(512))
    r6_value = (tl.load($(vsqrt_ptr) + r6_z, dtype=tl.float32) / 0.031622776601683805)
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(512)])
    tl.store($(vdiv_ptr) + r6_z, r6_value)
  }

def original6Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original6.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original6_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original6.surfaceBody s := by
  have h0 : bounds "vsqrt"=16384 := declared_bound ⟨8,by decide +kernel⟩ "vsqrt" rfl
  have h1 : bounds "vdiv"=16384 := declared_bound ⟨9,by decide +kernel⟩ "vdiv" rfl
  simp [original6,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [h0,h1]
      first
      | exact i.isLt.trans_le (by decide)

      | have hi:=i.isLt; omega

def original6Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original6.surfaceBody ["vdiv"] s where
  finish := (original6Run rest s).val
  done := (original6Run rest s).property
  safe := original6_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"vdiv" := by simpa using outside
    simp only [original6Run]
    exact dense_frame 512 "vdiv" _ _ r offset (Or.inl other)

def original6Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original6.surfaceBody, ["vdiv"], original6Execution rest⟩

#axiomsClean original6Execution

def original7 : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r7_z = tl.arange($(512))
    r7_value = (tl.load($(vdiv_ptr) + r7_z, dtype=tl.float32) + 0.00000001)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(512)])
    tl.store($(vadd_ptr) + r7_z, r7_value)
  }

def original7Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original7.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original7_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original7.surfaceBody s := by
  have h0 : bounds "vdiv"=16384 := declared_bound ⟨9,by decide +kernel⟩ "vdiv" rfl
  have h1 : bounds "vadd"=16384 := declared_bound ⟨10,by decide +kernel⟩ "vadd" rfl
  simp [original7,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [h0,h1]
      first
      | exact i.isLt.trans_le (by decide)

      | have hi:=i.isLt; omega

def original7Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original7.surfaceBody ["vadd"] s where
  finish := (original7Run rest s).val
  done := (original7Run rest s).property
  safe := original7_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"vadd" := by simpa using outside
    simp only [original7Run]
    exact dense_frame 512 "vadd" _ _ r offset (Or.inl other)

def original7Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original7.surfaceBody, ["vadd"], original7Execution rest⟩

#axiomsClean original7Execution

def original8 : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vlerp_ptr : RegionName := "vlerp"
  let vadd_ptr : RegionName := "vadd"
  let vaddcdiv_ptr : RegionName := "vaddcdiv"
  triton {
    r8_z = tl.arange($(512))
    r8_value = (tl.load($(vmul_ptr) + r8_z, dtype=tl.float32) + -0.010000000000000002 * (tl.load($(vlerp_ptr) + r8_z, dtype=tl.float32) / tl.load($(vadd_ptr) + r8_z, dtype=tl.float32)))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(512)])
    tl.store($(vaddcdiv_ptr) + r8_z, r8_value)
  }

def original8Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original8.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original8_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original8.surfaceBody s := by
  have h0 : bounds "vmul"=16384 := declared_bound ⟨4,by decide +kernel⟩ "vmul" rfl
  have h1 : bounds "vlerp"=16384 := declared_bound ⟨5,by decide +kernel⟩ "vlerp" rfl
  have h2 : bounds "vadd"=16384 := declared_bound ⟨10,by decide +kernel⟩ "vadd" rfl
  have h3 : bounds "vaddcdiv"=16384 := declared_bound ⟨11,by decide +kernel⟩ "vaddcdiv" rfl
  simp [original8,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [h0,h1,h2,h3]
      first
      | exact i.isLt.trans_le (by decide)

      | have hi:=i.isLt; omega

def original8Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original8.surfaceBody ["vaddcdiv"] s where
  finish := (original8Run rest s).val
  done := (original8Run rest s).property
  safe := original8_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"vaddcdiv" := by simpa using outside
    simp only [original8Run]
    exact dense_frame 512 "vaddcdiv" _ _ r offset (Or.inl other)

def original8Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original8.surfaceBody, ["vaddcdiv"], original8Execution rest⟩

#axiomsClean original8Execution

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
