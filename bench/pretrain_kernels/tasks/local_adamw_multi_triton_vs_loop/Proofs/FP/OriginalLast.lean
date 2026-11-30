import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def original288 : ComputeKernel :=
  let vaddcdiv_ptr : RegionName := "vaddcdiv"
  let vaddcdiv_1_ptr : RegionName := "vaddcdiv_1"
  let vaddcdiv_2_ptr : RegionName := "vaddcdiv_2"
  let vaddcdiv_3_ptr : RegionName := "vaddcdiv_3"
  let vaddcdiv_4_ptr : RegionName := "vaddcdiv_4"
  let vaddcdiv_5_ptr : RegionName := "vaddcdiv_5"
  let vaddcdiv_6_ptr : RegionName := "vaddcdiv_6"
  let vaddcdiv_7_ptr : RegionName := "vaddcdiv_7"
  let vaddcdiv_8_ptr : RegionName := "vaddcdiv_8"
  let vaddcdiv_9_ptr : RegionName := "vaddcdiv_9"
  let vaddcdiv_10_ptr : RegionName := "vaddcdiv_10"
  let vaddcdiv_11_ptr : RegionName := "vaddcdiv_11"
  let vaddcdiv_12_ptr : RegionName := "vaddcdiv_12"
  let vaddcdiv_13_ptr : RegionName := "vaddcdiv_13"
  let vaddcdiv_14_ptr : RegionName := "vaddcdiv_14"
  let vaddcdiv_15_ptr : RegionName := "vaddcdiv_15"
  let vaddcdiv_16_ptr : RegionName := "vaddcdiv_16"
  let vaddcdiv_17_ptr : RegionName := "vaddcdiv_17"
  let vaddcdiv_18_ptr : RegionName := "vaddcdiv_18"
  let vaddcdiv_19_ptr : RegionName := "vaddcdiv_19"
  let vaddcdiv_20_ptr : RegionName := "vaddcdiv_20"
  let vaddcdiv_21_ptr : RegionName := "vaddcdiv_21"
  let vaddcdiv_22_ptr : RegionName := "vaddcdiv_22"
  let vaddcdiv_23_ptr : RegionName := "vaddcdiv_23"
  let vaddcdiv_24_ptr : RegionName := "vaddcdiv_24"
  let vaddcdiv_25_ptr : RegionName := "vaddcdiv_25"
  let vaddcdiv_26_ptr : RegionName := "vaddcdiv_26"
  let vaddcdiv_27_ptr : RegionName := "vaddcdiv_27"
  let vaddcdiv_28_ptr : RegionName := "vaddcdiv_28"
  let vaddcdiv_29_ptr : RegionName := "vaddcdiv_29"
  let vaddcdiv_30_ptr : RegionName := "vaddcdiv_30"
  let vaddcdiv_31_ptr : RegionName := "vaddcdiv_31"
  let vstack_ptr : RegionName := "vstack"
  triton {
    r288_z = tl.arange($(16384))
    r288_value = tl.where(((r288_z / $(512)) % $(32)) < $(1), tl.load($(vaddcdiv_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(2), tl.load($(vaddcdiv_1_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(3), tl.load($(vaddcdiv_2_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(4), tl.load($(vaddcdiv_3_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(5), tl.load($(vaddcdiv_4_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(6), tl.load($(vaddcdiv_5_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(7), tl.load($(vaddcdiv_6_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(8), tl.load($(vaddcdiv_7_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(9), tl.load($(vaddcdiv_8_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(10), tl.load($(vaddcdiv_9_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(11), tl.load($(vaddcdiv_10_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(12), tl.load($(vaddcdiv_11_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(13), tl.load($(vaddcdiv_12_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(14), tl.load($(vaddcdiv_13_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(15), tl.load($(vaddcdiv_14_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(16), tl.load($(vaddcdiv_15_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(17), tl.load($(vaddcdiv_16_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(18), tl.load($(vaddcdiv_17_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(19), tl.load($(vaddcdiv_18_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(20), tl.load($(vaddcdiv_19_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(21), tl.load($(vaddcdiv_20_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(22), tl.load($(vaddcdiv_21_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(23), tl.load($(vaddcdiv_22_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(24), tl.load($(vaddcdiv_23_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(25), tl.load($(vaddcdiv_24_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(26), tl.load($(vaddcdiv_25_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(27), tl.load($(vaddcdiv_26_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(28), tl.load($(vaddcdiv_27_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(29), tl.load($(vaddcdiv_28_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(30), tl.load($(vaddcdiv_29_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.where(((r288_z / $(512)) % $(32)) < $(31), tl.load($(vaddcdiv_30_ptr) + (r288_z % $(512)), dtype=tl.float32), tl.load($(vaddcdiv_31_ptr) + (r288_z % $(512)), dtype=tl.float32))))))))))))))))))))))))))))))))
    r288_value = r288_value.to(tl.float32)
    r288_value = tl.broadcast_to(r288_value, [$(16384)])
    tl.store($(vstack_ptr) + r288_z, r288_value)
  }

def original288Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original288.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original288,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original288_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original288.surfaceBody s := by
  have h0 : bounds "vaddcdiv"=16384 := declared_bound ⟨11,by decide +kernel⟩ "vaddcdiv" rfl
  have h1 : bounds "vaddcdiv_1"=16384 := declared_bound ⟨20,by decide +kernel⟩ "vaddcdiv_1" rfl
  have h2 : bounds "vaddcdiv_2"=16384 := declared_bound ⟨29,by decide +kernel⟩ "vaddcdiv_2" rfl
  have h3 : bounds "vaddcdiv_3"=16384 := declared_bound ⟨38,by decide +kernel⟩ "vaddcdiv_3" rfl
  have h4 : bounds "vaddcdiv_4"=16384 := declared_bound ⟨47,by decide +kernel⟩ "vaddcdiv_4" rfl
  have h5 : bounds "vaddcdiv_5"=16384 := declared_bound ⟨56,by decide +kernel⟩ "vaddcdiv_5" rfl
  have h6 : bounds "vaddcdiv_6"=16384 := declared_bound ⟨65,by decide +kernel⟩ "vaddcdiv_6" rfl
  have h7 : bounds "vaddcdiv_7"=16384 := declared_bound ⟨74,by decide +kernel⟩ "vaddcdiv_7" rfl
  have h8 : bounds "vaddcdiv_8"=16384 := declared_bound ⟨83,by decide +kernel⟩ "vaddcdiv_8" rfl
  have h9 : bounds "vaddcdiv_9"=16384 := declared_bound ⟨92,by decide +kernel⟩ "vaddcdiv_9" rfl
  have h10 : bounds "vaddcdiv_10"=16384 := declared_bound ⟨101,by decide +kernel⟩ "vaddcdiv_10" rfl
  have h11 : bounds "vaddcdiv_11"=16384 := declared_bound ⟨110,by decide +kernel⟩ "vaddcdiv_11" rfl
  have h12 : bounds "vaddcdiv_12"=16384 := declared_bound ⟨119,by decide +kernel⟩ "vaddcdiv_12" rfl
  have h13 : bounds "vaddcdiv_13"=16384 := declared_bound ⟨128,by decide +kernel⟩ "vaddcdiv_13" rfl
  have h14 : bounds "vaddcdiv_14"=16384 := declared_bound ⟨137,by decide +kernel⟩ "vaddcdiv_14" rfl
  have h15 : bounds "vaddcdiv_15"=16384 := declared_bound ⟨146,by decide +kernel⟩ "vaddcdiv_15" rfl
  have h16 : bounds "vaddcdiv_16"=16384 := declared_bound ⟨155,by decide +kernel⟩ "vaddcdiv_16" rfl
  have h17 : bounds "vaddcdiv_17"=16384 := declared_bound ⟨164,by decide +kernel⟩ "vaddcdiv_17" rfl
  have h18 : bounds "vaddcdiv_18"=16384 := declared_bound ⟨173,by decide +kernel⟩ "vaddcdiv_18" rfl
  have h19 : bounds "vaddcdiv_19"=16384 := declared_bound ⟨182,by decide +kernel⟩ "vaddcdiv_19" rfl
  have h20 : bounds "vaddcdiv_20"=16384 := declared_bound ⟨191,by decide +kernel⟩ "vaddcdiv_20" rfl
  have h21 : bounds "vaddcdiv_21"=16384 := declared_bound ⟨200,by decide +kernel⟩ "vaddcdiv_21" rfl
  have h22 : bounds "vaddcdiv_22"=16384 := declared_bound ⟨209,by decide +kernel⟩ "vaddcdiv_22" rfl
  have h23 : bounds "vaddcdiv_23"=16384 := declared_bound ⟨218,by decide +kernel⟩ "vaddcdiv_23" rfl
  have h24 : bounds "vaddcdiv_24"=16384 := declared_bound ⟨227,by decide +kernel⟩ "vaddcdiv_24" rfl
  have h25 : bounds "vaddcdiv_25"=16384 := declared_bound ⟨236,by decide +kernel⟩ "vaddcdiv_25" rfl
  have h26 : bounds "vaddcdiv_26"=16384 := declared_bound ⟨245,by decide +kernel⟩ "vaddcdiv_26" rfl
  have h27 : bounds "vaddcdiv_27"=16384 := declared_bound ⟨254,by decide +kernel⟩ "vaddcdiv_27" rfl
  have h28 : bounds "vaddcdiv_28"=16384 := declared_bound ⟨263,by decide +kernel⟩ "vaddcdiv_28" rfl
  have h29 : bounds "vaddcdiv_29"=16384 := declared_bound ⟨272,by decide +kernel⟩ "vaddcdiv_29" rfl
  have h30 : bounds "vaddcdiv_30"=16384 := declared_bound ⟨281,by decide +kernel⟩ "vaddcdiv_30" rfl
  have h31 : bounds "vaddcdiv_31"=16384 := declared_bound ⟨290,by decide +kernel⟩ "vaddcdiv_31" rfl
  have h32 : bounds "vstack"=16384 := declared_bound ⟨291,by decide +kernel⟩ "vstack" rfl
  have addr0 (j : Fin 16384) : (j.val % 512) < 16384 := by have hi:=j.isLt; omega
  simp [original288,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    numericEq,numericLt,numericLe,natLt,natLe,integralFloorDiv,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | intro i
      simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32]
      first
      | exact i.isLt.trans_le (by decide)
      | exact addr0 i
      | have hi:=i.isLt; omega

def original288Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original288.surfaceBody ["vstack"] s where
  finish := (original288Run rest s).val
  done := (original288Run rest s).property
  safe := original288_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"vstack" := by simpa using outside
    simp only [original288Run]
    exact dense_frame 16384 "vstack" _ _ r offset (Or.inl other)

def original288Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original288.surfaceBody, ["vstack"], original288Execution rest⟩

#axiomsClean original288Execution

def original289 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vstack_ptr : RegionName := "vstack"
  triton {
    z = tl.arange($(16384))
    value = tl.load($(vstack_ptr) + ((((z / $(512)) % $(32)) * $(512)) + (z % $(512))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(16384)])
    tl.store($(out_ptr) + z, value)
  }

def original289Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) original289.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [original289,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem original289_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds original289.surfaceBody s := by
  have h0 : bounds "vstack"=16384 := declared_bound ⟨291,by decide +kernel⟩ "vstack" rfl
  have h1 : bounds "out"=16384 := declared_bound ⟨2,by decide +kernel⟩ "out" rfl
  have addr0 (j : Fin 16384) : ((((j.val / 512) % 32) * 512) + (j.val % 512)) < 16384 := by have hi:=j.isLt; omega
  simp [original289,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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
      | exact addr0 i
      | have hi:=i.isLt; omega

def original289Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) original289.surfaceBody ["out"] s where
  finish := (original289Run rest s).val
  done := (original289Run rest s).property
  safe := original289_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"out" := by simpa using outside
    simp only [original289Run]
    exact dense_frame 16384 "out" _ _ r offset (Or.inl other)

def original289Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨original289.surfaceBody, ["out"], original289Execution rest⟩

#axiomsClean original289Execution

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
