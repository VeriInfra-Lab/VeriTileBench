import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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

def candidate0Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate0.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate0_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate0.surfaceBody s := by
  have h0 : bounds "input0"=16384 := declared_bound ⟨1,by decide +kernel⟩ "input0" rfl
  have h1 : bounds "candidate_vto_copy"=16384 := declared_bound ⟨292,by decide +kernel⟩ "candidate_vto_copy" rfl
  simp [candidate0,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate0Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate0.surfaceBody ["candidate_vto_copy"] s where
  finish := (candidate0Run rest s).val
  done := (candidate0Run rest s).property
  safe := candidate0_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vto_copy" := by simpa using outside
    simp only [candidate0Run]
    exact dense_frame 512 "candidate_vto_copy" _ _ r offset (Or.inl other)

def candidate0Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate0.surfaceBody, ["candidate_vto_copy"], candidate0Execution rest⟩

#axiomsClean candidate0Execution

def candidate1 : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let candidate_vfma_ptr : RegionName := "candidate_vfma"
  triton {
    r1_z = tl.arange($(512))
    r1_value = tl.fma(tl.cast(tl.load($(parameter0_ptr) + r1_z, dtype=tl.float32), tl.float32), tl.cast(0.99999, tl.float32), tl.cast(0.0, tl.float32))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(512)])
    tl.store($(candidate_vfma_ptr) + r1_z, r1_value)
  }

def candidate1Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate1.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate1_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate1.surfaceBody s := by
  have h0 : bounds "parameter0"=16384 := declared_bound ⟨0,by decide +kernel⟩ "parameter0" rfl
  have h1 : bounds "candidate_vfma"=16384 := declared_bound ⟨293,by decide +kernel⟩ "candidate_vfma" rfl
  simp [candidate1,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate1Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate1.surfaceBody ["candidate_vfma"] s where
  finish := (candidate1Run rest s).val
  done := (candidate1Run rest s).property
  safe := candidate1_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vfma" := by simpa using outside
    simp only [candidate1Run]
    exact dense_frame 512 "candidate_vfma" _ _ r offset (Or.inl other)

def candidate1Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate1.surfaceBody, ["candidate_vfma"], candidate1Execution rest⟩

#axiomsClean candidate1Execution

def candidate2 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  triton {
    r2_z = tl.arange($(512))
    r2_value = (tl.load($(candidate_vto_copy_ptr) + r2_z, dtype=tl.float32) - 0.0)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(512)])
    tl.store($(candidate_vsub_ptr) + r2_z, r2_value)
  }

def candidate2Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate2.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate2_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate2.surfaceBody s := by
  have h0 : bounds "candidate_vto_copy"=16384 := declared_bound ⟨292,by decide +kernel⟩ "candidate_vto_copy" rfl
  have h1 : bounds "candidate_vsub"=16384 := declared_bound ⟨294,by decide +kernel⟩ "candidate_vsub" rfl
  simp [candidate2,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate2Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate2.surfaceBody ["candidate_vsub"] s where
  finish := (candidate2Run rest s).val
  done := (candidate2Run rest s).property
  safe := candidate2_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vsub" := by simpa using outside
    simp only [candidate2Run]
    exact dense_frame 512 "candidate_vsub" _ _ r offset (Or.inl other)

def candidate2Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate2.surfaceBody, ["candidate_vsub"], candidate2Execution rest⟩

#axiomsClean candidate2Execution

def candidate3 : ComputeKernel :=
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vfma_1_ptr : RegionName := "candidate_vfma_1"
  triton {
    r3_z = tl.arange($(512))
    r3_value = tl.fma(tl.cast(0.09999999999999998, tl.float32), tl.cast(tl.load($(candidate_vsub_ptr) + r3_z, dtype=tl.float32), tl.float32), tl.cast(0.0, tl.float32))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(512)])
    tl.store($(candidate_vfma_1_ptr) + r3_z, r3_value)
  }

def candidate3Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate3.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate3_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate3.surfaceBody s := by
  have h0 : bounds "candidate_vsub"=16384 := declared_bound ⟨294,by decide +kernel⟩ "candidate_vsub" rfl
  have h1 : bounds "candidate_vfma_1"=16384 := declared_bound ⟨295,by decide +kernel⟩ "candidate_vfma_1" rfl
  simp [candidate3,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate3Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate3.surfaceBody ["candidate_vfma_1"] s where
  finish := (candidate3Run rest s).val
  done := (candidate3Run rest s).property
  safe := candidate3_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vfma_1" := by simpa using outside
    simp only [candidate3Run]
    exact dense_frame 512 "candidate_vfma_1" _ _ r offset (Or.inl other)

def candidate3Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate3.surfaceBody, ["candidate_vfma_1"], candidate3Execution rest⟩

#axiomsClean candidate3Execution

def candidate4 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vfma_2_ptr : RegionName := "candidate_vfma_2"
  triton {
    r4_z = tl.arange($(512))
    r4_value = tl.fma(tl.cast(tl.load($(candidate_vto_copy_ptr) + r4_z, dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vto_copy_ptr) + r4_z, dtype=tl.float32), tl.float32), tl.cast(0.0, tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(512)])
    tl.store($(candidate_vfma_2_ptr) + r4_z, r4_value)
  }

def candidate4Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate4.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate4_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate4.surfaceBody s := by
  have h0 : bounds "candidate_vto_copy"=16384 := declared_bound ⟨292,by decide +kernel⟩ "candidate_vto_copy" rfl
  have h1 : bounds "candidate_vfma_2"=16384 := declared_bound ⟨296,by decide +kernel⟩ "candidate_vfma_2" rfl
  simp [candidate4,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate4Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate4.surfaceBody ["candidate_vfma_2"] s where
  finish := (candidate4Run rest s).val
  done := (candidate4Run rest s).property
  safe := candidate4_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vfma_2" := by simpa using outside
    simp only [candidate4Run]
    exact dense_frame 512 "candidate_vfma_2" _ _ r offset (Or.inl other)

def candidate4Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate4.surfaceBody, ["candidate_vfma_2"], candidate4Execution rest⟩

#axiomsClean candidate4Execution

def candidate5 : ComputeKernel :=
  let candidate_vfma_3_ptr : RegionName := "candidate_vfma_3"
  triton {
    r5_z = tl.arange($(512))
    r5_value = tl.fma(tl.cast(0.0, tl.float32), tl.cast(0.999, tl.float32), tl.cast(0.0, tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(512)])
    tl.store($(candidate_vfma_3_ptr) + r5_z, r5_value)
  }

def candidate5Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate5.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate5_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate5.surfaceBody s := by
  have h0 : bounds "candidate_vfma_3"=16384 := declared_bound ⟨297,by decide +kernel⟩ "candidate_vfma_3" rfl
  simp [candidate5,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate5Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate5.surfaceBody ["candidate_vfma_3"] s where
  finish := (candidate5Run rest s).val
  done := (candidate5Run rest s).property
  safe := candidate5_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vfma_3" := by simpa using outside
    simp only [candidate5Run]
    exact dense_frame 512 "candidate_vfma_3" _ _ r offset (Or.inl other)

def candidate5Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate5.surfaceBody, ["candidate_vfma_3"], candidate5Execution rest⟩

#axiomsClean candidate5Execution

def candidate6 : ComputeKernel :=
  let candidate_vfma_2_ptr : RegionName := "candidate_vfma_2"
  let candidate_vfma_3_ptr : RegionName := "candidate_vfma_3"
  let candidate_vfma_4_ptr : RegionName := "candidate_vfma_4"
  triton {
    r6_z = tl.arange($(512))
    r6_value = tl.fma(tl.cast(tl.load($(candidate_vfma_2_ptr) + r6_z, dtype=tl.float32), tl.float32), tl.cast(0.0010000000000000009, tl.float32), tl.cast(tl.load($(candidate_vfma_3_ptr) + r6_z, dtype=tl.float32), tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(512)])
    tl.store($(candidate_vfma_4_ptr) + r6_z, r6_value)
  }

def candidate6Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate6.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate6_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate6.surfaceBody s := by
  have h0 : bounds "candidate_vfma_2"=16384 := declared_bound ⟨296,by decide +kernel⟩ "candidate_vfma_2" rfl
  have h1 : bounds "candidate_vfma_3"=16384 := declared_bound ⟨297,by decide +kernel⟩ "candidate_vfma_3" rfl
  have h2 : bounds "candidate_vfma_4"=16384 := declared_bound ⟨298,by decide +kernel⟩ "candidate_vfma_4" rfl
  simp [candidate6,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate6Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate6.surfaceBody ["candidate_vfma_4"] s where
  finish := (candidate6Run rest s).val
  done := (candidate6Run rest s).property
  safe := candidate6_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vfma_4" := by simpa using outside
    simp only [candidate6Run]
    exact dense_frame 512 "candidate_vfma_4" _ _ r offset (Or.inl other)

def candidate6Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate6.surfaceBody, ["candidate_vfma_4"], candidate6Execution rest⟩

#axiomsClean candidate6Execution

def candidate7 : ComputeKernel :=
  let candidate_vfma_4_ptr : RegionName := "candidate_vfma_4"
  let candidate_vsqrt_ptr : RegionName := "candidate_vsqrt"
  triton {
    r7_z = tl.arange($(512))
    r7_value = tl.sqrt(tl.load($(candidate_vfma_4_ptr) + r7_z, dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(512)])
    tl.store($(candidate_vsqrt_ptr) + r7_z, r7_value)
  }

def candidate7Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate7.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate7_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate7.surfaceBody s := by
  have h0 : bounds "candidate_vfma_4"=16384 := declared_bound ⟨298,by decide +kernel⟩ "candidate_vfma_4" rfl
  have h1 : bounds "candidate_vsqrt"=16384 := declared_bound ⟨299,by decide +kernel⟩ "candidate_vsqrt" rfl
  simp [candidate7,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate7Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate7.surfaceBody ["candidate_vsqrt"] s where
  finish := (candidate7Run rest s).val
  done := (candidate7Run rest s).property
  safe := candidate7_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vsqrt" := by simpa using outside
    simp only [candidate7Run]
    exact dense_frame 512 "candidate_vsqrt" _ _ r offset (Or.inl other)

def candidate7Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate7.surfaceBody, ["candidate_vsqrt"], candidate7Execution rest⟩

#axiomsClean candidate7Execution

def candidate8 : ComputeKernel :=
  let candidate_vsqrt_ptr : RegionName := "candidate_vsqrt"
  let candidate_vfma_5_ptr : RegionName := "candidate_vfma_5"
  triton {
    r8_z = tl.arange($(512))
    r8_value = tl.fma(tl.cast(tl.load($(candidate_vsqrt_ptr) + r8_z, dtype=tl.float32), tl.float32), tl.cast(31.622776601683782, tl.float32), tl.cast(0.0, tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(512)])
    tl.store($(candidate_vfma_5_ptr) + r8_z, r8_value)
  }

def candidate8Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate8.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate8_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate8.surfaceBody s := by
  have h0 : bounds "candidate_vsqrt"=16384 := declared_bound ⟨299,by decide +kernel⟩ "candidate_vsqrt" rfl
  have h1 : bounds "candidate_vfma_5"=16384 := declared_bound ⟨300,by decide +kernel⟩ "candidate_vfma_5" rfl
  simp [candidate8,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate8Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate8.surfaceBody ["candidate_vfma_5"] s where
  finish := (candidate8Run rest s).val
  done := (candidate8Run rest s).property
  safe := candidate8_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vfma_5" := by simpa using outside
    simp only [candidate8Run]
    exact dense_frame 512 "candidate_vfma_5" _ _ r offset (Or.inl other)

def candidate8Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate8.surfaceBody, ["candidate_vfma_5"], candidate8Execution rest⟩

#axiomsClean candidate8Execution

def candidate9 : ComputeKernel :=
  let candidate_vfma_5_ptr : RegionName := "candidate_vfma_5"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r9_z = tl.arange($(512))
    r9_value = (tl.load($(candidate_vfma_5_ptr) + r9_z, dtype=tl.float32) + 0.00000001)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(512)])
    tl.store($(candidate_vadd_ptr) + r9_z, r9_value)
  }

def candidate9Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate9.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate9_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate9.surfaceBody s := by
  have h0 : bounds "candidate_vfma_5"=16384 := declared_bound ⟨300,by decide +kernel⟩ "candidate_vfma_5" rfl
  have h1 : bounds "candidate_vadd"=16384 := declared_bound ⟨301,by decide +kernel⟩ "candidate_vadd" rfl
  simp [candidate9,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate9Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate9.surfaceBody ["candidate_vadd"] s where
  finish := (candidate9Run rest s).val
  done := (candidate9Run rest s).property
  safe := candidate9_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vadd" := by simpa using outside
    simp only [candidate9Run]
    exact dense_frame 512 "candidate_vadd" _ _ r offset (Or.inl other)

def candidate9Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate9.surfaceBody, ["candidate_vadd"], candidate9Execution rest⟩

#axiomsClean candidate9Execution

def candidate10 : ComputeKernel :=
  let candidate_vfma_1_ptr : RegionName := "candidate_vfma_1"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  triton {
    r10_z = tl.arange($(512))
    r10_value = (tl.load($(candidate_vfma_1_ptr) + r10_z, dtype=tl.float32) / tl.load($(candidate_vadd_ptr) + r10_z, dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(512)])
    tl.store($(candidate_vdiv_ptr) + r10_z, r10_value)
  }

def candidate10Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate10.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate10_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate10.surfaceBody s := by
  have h0 : bounds "candidate_vfma_1"=16384 := declared_bound ⟨295,by decide +kernel⟩ "candidate_vfma_1" rfl
  have h1 : bounds "candidate_vadd"=16384 := declared_bound ⟨301,by decide +kernel⟩ "candidate_vadd" rfl
  have h2 : bounds "candidate_vdiv"=16384 := declared_bound ⟨302,by decide +kernel⟩ "candidate_vdiv" rfl
  simp [candidate10,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate10Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate10.surfaceBody ["candidate_vdiv"] s where
  finish := (candidate10Run rest s).val
  done := (candidate10Run rest s).property
  safe := candidate10_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vdiv" := by simpa using outside
    simp only [candidate10Run]
    exact dense_frame 512 "candidate_vdiv" _ _ r offset (Or.inl other)

def candidate10Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate10.surfaceBody, ["candidate_vdiv"], candidate10Execution rest⟩

#axiomsClean candidate10Execution

def candidate11 : ComputeKernel :=
  let candidate_vfma_ptr : RegionName := "candidate_vfma"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vfma_6_ptr : RegionName := "candidate_vfma_6"
  triton {
    r11_z = tl.arange($(512))
    r11_value = tl.fma(tl.cast(-0.010000000000000002, tl.float32), tl.cast(tl.load($(candidate_vdiv_ptr) + r11_z, dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vfma_ptr) + r11_z, dtype=tl.float32), tl.float32))
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(512)])
    tl.store($(candidate_vfma_6_ptr) + r11_z, r11_value)
  }

def candidate11Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate11.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate11_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate11.surfaceBody s := by
  have h0 : bounds "candidate_vdiv"=16384 := declared_bound ⟨302,by decide +kernel⟩ "candidate_vdiv" rfl
  have h1 : bounds "candidate_vfma"=16384 := declared_bound ⟨293,by decide +kernel⟩ "candidate_vfma" rfl
  have h2 : bounds "candidate_vfma_6"=16384 := declared_bound ⟨303,by decide +kernel⟩ "candidate_vfma_6" rfl
  simp [candidate11,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate11Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate11.surfaceBody ["candidate_vfma_6"] s where
  finish := (candidate11Run rest s).val
  done := (candidate11Run rest s).property
  safe := candidate11_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vfma_6" := by simpa using outside
    simp only [candidate11Run]
    exact dense_frame 512 "candidate_vfma_6" _ _ r offset (Or.inl other)

def candidate11Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate11.surfaceBody, ["candidate_vfma_6"], candidate11Execution rest⟩

#axiomsClean candidate11Execution

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
