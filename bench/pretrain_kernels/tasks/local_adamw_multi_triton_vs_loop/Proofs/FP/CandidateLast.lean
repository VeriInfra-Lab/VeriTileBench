import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def candidate384 : ComputeKernel :=
  let candidate_vfma_6_ptr : RegionName := "candidate_vfma_6"
  let candidate_vfma_13_ptr : RegionName := "candidate_vfma_13"
  let candidate_vfma_20_ptr : RegionName := "candidate_vfma_20"
  let candidate_vfma_27_ptr : RegionName := "candidate_vfma_27"
  let candidate_vfma_34_ptr : RegionName := "candidate_vfma_34"
  let candidate_vfma_41_ptr : RegionName := "candidate_vfma_41"
  let candidate_vfma_48_ptr : RegionName := "candidate_vfma_48"
  let candidate_vfma_55_ptr : RegionName := "candidate_vfma_55"
  let candidate_vfma_62_ptr : RegionName := "candidate_vfma_62"
  let candidate_vfma_69_ptr : RegionName := "candidate_vfma_69"
  let candidate_vfma_76_ptr : RegionName := "candidate_vfma_76"
  let candidate_vfma_83_ptr : RegionName := "candidate_vfma_83"
  let candidate_vfma_90_ptr : RegionName := "candidate_vfma_90"
  let candidate_vfma_97_ptr : RegionName := "candidate_vfma_97"
  let candidate_vfma_104_ptr : RegionName := "candidate_vfma_104"
  let candidate_vfma_111_ptr : RegionName := "candidate_vfma_111"
  let candidate_vfma_118_ptr : RegionName := "candidate_vfma_118"
  let candidate_vfma_125_ptr : RegionName := "candidate_vfma_125"
  let candidate_vfma_132_ptr : RegionName := "candidate_vfma_132"
  let candidate_vfma_139_ptr : RegionName := "candidate_vfma_139"
  let candidate_vfma_146_ptr : RegionName := "candidate_vfma_146"
  let candidate_vfma_153_ptr : RegionName := "candidate_vfma_153"
  let candidate_vfma_160_ptr : RegionName := "candidate_vfma_160"
  let candidate_vfma_167_ptr : RegionName := "candidate_vfma_167"
  let candidate_vfma_174_ptr : RegionName := "candidate_vfma_174"
  let candidate_vfma_181_ptr : RegionName := "candidate_vfma_181"
  let candidate_vfma_188_ptr : RegionName := "candidate_vfma_188"
  let candidate_vfma_195_ptr : RegionName := "candidate_vfma_195"
  let candidate_vfma_202_ptr : RegionName := "candidate_vfma_202"
  let candidate_vfma_209_ptr : RegionName := "candidate_vfma_209"
  let candidate_vfma_216_ptr : RegionName := "candidate_vfma_216"
  let candidate_vfma_223_ptr : RegionName := "candidate_vfma_223"
  let candidate_vstack_ptr : RegionName := "candidate_vstack"
  triton {
    r384_z = tl.arange($(16384))
    r384_value = tl.where(((r384_z / $(512)) % $(32)) < $(1), tl.load($(candidate_vfma_6_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(2), tl.load($(candidate_vfma_13_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(3), tl.load($(candidate_vfma_20_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(4), tl.load($(candidate_vfma_27_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(5), tl.load($(candidate_vfma_34_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(6), tl.load($(candidate_vfma_41_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(7), tl.load($(candidate_vfma_48_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(8), tl.load($(candidate_vfma_55_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(9), tl.load($(candidate_vfma_62_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(10), tl.load($(candidate_vfma_69_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(11), tl.load($(candidate_vfma_76_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(12), tl.load($(candidate_vfma_83_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(13), tl.load($(candidate_vfma_90_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(14), tl.load($(candidate_vfma_97_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(15), tl.load($(candidate_vfma_104_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(16), tl.load($(candidate_vfma_111_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(17), tl.load($(candidate_vfma_118_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(18), tl.load($(candidate_vfma_125_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(19), tl.load($(candidate_vfma_132_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(20), tl.load($(candidate_vfma_139_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(21), tl.load($(candidate_vfma_146_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(22), tl.load($(candidate_vfma_153_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(23), tl.load($(candidate_vfma_160_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(24), tl.load($(candidate_vfma_167_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(25), tl.load($(candidate_vfma_174_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(26), tl.load($(candidate_vfma_181_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(27), tl.load($(candidate_vfma_188_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(28), tl.load($(candidate_vfma_195_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(29), tl.load($(candidate_vfma_202_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(30), tl.load($(candidate_vfma_209_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.where(((r384_z / $(512)) % $(32)) < $(31), tl.load($(candidate_vfma_216_ptr) + (r384_z % $(512)), dtype=tl.float32), tl.load($(candidate_vfma_223_ptr) + (r384_z % $(512)), dtype=tl.float32))))))))))))))))))))))))))))))))
    r384_value = r384_value.to(tl.float32)
    r384_value = tl.broadcast_to(r384_value, [$(16384)])
    tl.store($(candidate_vstack_ptr) + r384_z, r384_value)
  }

def candidate384Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate384.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate384,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate384_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate384.surfaceBody s := by
  have h0 : bounds "candidate_vfma_6"=16384 := declared_bound ⟨303,by decide +kernel⟩ "candidate_vfma_6" rfl
  have h1 : bounds "candidate_vfma_13"=16384 := declared_bound ⟨315,by decide +kernel⟩ "candidate_vfma_13" rfl
  have h2 : bounds "candidate_vfma_20"=16384 := declared_bound ⟨327,by decide +kernel⟩ "candidate_vfma_20" rfl
  have h3 : bounds "candidate_vfma_27"=16384 := declared_bound ⟨339,by decide +kernel⟩ "candidate_vfma_27" rfl
  have h4 : bounds "candidate_vfma_34"=16384 := declared_bound ⟨351,by decide +kernel⟩ "candidate_vfma_34" rfl
  have h5 : bounds "candidate_vfma_41"=16384 := declared_bound ⟨363,by decide +kernel⟩ "candidate_vfma_41" rfl
  have h6 : bounds "candidate_vfma_48"=16384 := declared_bound ⟨375,by decide +kernel⟩ "candidate_vfma_48" rfl
  have h7 : bounds "candidate_vfma_55"=16384 := declared_bound ⟨387,by decide +kernel⟩ "candidate_vfma_55" rfl
  have h8 : bounds "candidate_vfma_62"=16384 := declared_bound ⟨399,by decide +kernel⟩ "candidate_vfma_62" rfl
  have h9 : bounds "candidate_vfma_69"=16384 := declared_bound ⟨411,by decide +kernel⟩ "candidate_vfma_69" rfl
  have h10 : bounds "candidate_vfma_76"=16384 := declared_bound ⟨423,by decide +kernel⟩ "candidate_vfma_76" rfl
  have h11 : bounds "candidate_vfma_83"=16384 := declared_bound ⟨435,by decide +kernel⟩ "candidate_vfma_83" rfl
  have h12 : bounds "candidate_vfma_90"=16384 := declared_bound ⟨447,by decide +kernel⟩ "candidate_vfma_90" rfl
  have h13 : bounds "candidate_vfma_97"=16384 := declared_bound ⟨459,by decide +kernel⟩ "candidate_vfma_97" rfl
  have h14 : bounds "candidate_vfma_104"=16384 := declared_bound ⟨471,by decide +kernel⟩ "candidate_vfma_104" rfl
  have h15 : bounds "candidate_vfma_111"=16384 := declared_bound ⟨483,by decide +kernel⟩ "candidate_vfma_111" rfl
  have h16 : bounds "candidate_vfma_118"=16384 := declared_bound ⟨495,by decide +kernel⟩ "candidate_vfma_118" rfl
  have h17 : bounds "candidate_vfma_125"=16384 := declared_bound ⟨507,by decide +kernel⟩ "candidate_vfma_125" rfl
  have h18 : bounds "candidate_vfma_132"=16384 := declared_bound ⟨519,by decide +kernel⟩ "candidate_vfma_132" rfl
  have h19 : bounds "candidate_vfma_139"=16384 := declared_bound ⟨531,by decide +kernel⟩ "candidate_vfma_139" rfl
  have h20 : bounds "candidate_vfma_146"=16384 := declared_bound ⟨543,by decide +kernel⟩ "candidate_vfma_146" rfl
  have h21 : bounds "candidate_vfma_153"=16384 := declared_bound ⟨555,by decide +kernel⟩ "candidate_vfma_153" rfl
  have h22 : bounds "candidate_vfma_160"=16384 := declared_bound ⟨567,by decide +kernel⟩ "candidate_vfma_160" rfl
  have h23 : bounds "candidate_vfma_167"=16384 := declared_bound ⟨579,by decide +kernel⟩ "candidate_vfma_167" rfl
  have h24 : bounds "candidate_vfma_174"=16384 := declared_bound ⟨591,by decide +kernel⟩ "candidate_vfma_174" rfl
  have h25 : bounds "candidate_vfma_181"=16384 := declared_bound ⟨603,by decide +kernel⟩ "candidate_vfma_181" rfl
  have h26 : bounds "candidate_vfma_188"=16384 := declared_bound ⟨615,by decide +kernel⟩ "candidate_vfma_188" rfl
  have h27 : bounds "candidate_vfma_195"=16384 := declared_bound ⟨627,by decide +kernel⟩ "candidate_vfma_195" rfl
  have h28 : bounds "candidate_vfma_202"=16384 := declared_bound ⟨639,by decide +kernel⟩ "candidate_vfma_202" rfl
  have h29 : bounds "candidate_vfma_209"=16384 := declared_bound ⟨651,by decide +kernel⟩ "candidate_vfma_209" rfl
  have h30 : bounds "candidate_vfma_216"=16384 := declared_bound ⟨663,by decide +kernel⟩ "candidate_vfma_216" rfl
  have h31 : bounds "candidate_vfma_223"=16384 := declared_bound ⟨675,by decide +kernel⟩ "candidate_vfma_223" rfl
  have h32 : bounds "candidate_vstack"=16384 := declared_bound ⟨676,by decide +kernel⟩ "candidate_vstack" rfl
  have addr0 (j : Fin 16384) : (j.val % 512) < 16384 := by have hi:=j.isLt; omega
  simp [candidate384,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate384Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate384.surfaceBody ["candidate_vstack"] s where
  finish := (candidate384Run rest s).val
  done := (candidate384Run rest s).property
  safe := candidate384_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"candidate_vstack" := by simpa using outside
    simp only [candidate384Run]
    exact dense_frame 16384 "candidate_vstack" _ _ r offset (Or.inl other)

def candidate384Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate384.surfaceBody, ["candidate_vstack"], candidate384Execution rest⟩

#axiomsClean candidate384Execution

def candidate385 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vstack_ptr : RegionName := "candidate_vstack"
  triton {
    z = tl.arange($(16384))
    value = tl.load($(candidate_vstack_ptr) + ((((z / $(512)) % $(32)) * $(512)) + (z % $(512))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(16384)])
    tl.store($(out_ptr) + z, value)
  }

def candidate385Run (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) candidate385.surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate385,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,
    model_fma]
  rfl

theorem candidate385_safe (rest : Algebra Word) (s : State Word) :
    Safety.traceSafeList (model rest) bounds candidate385.surfaceBody s := by
  have h0 : bounds "candidate_vstack"=16384 := declared_bound ⟨676,by decide +kernel⟩ "candidate_vstack" rfl
  have h1 : bounds "out"=16384 := declared_bound ⟨2,by decide +kernel⟩ "out" rfl
  have addr0 (j : Fin 16384) : ((((j.val / 512) % 32) * 512) + (j.val % 512)) < 16384 := by have hi:=j.isLt; omega
  simp [candidate385,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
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

def candidate385Execution (rest : Algebra Word) (s : State Word) :
    Execution (model rest) candidate385.surfaceBody ["out"] s where
  finish := (candidate385Run rest s).val
  done := (candidate385Run rest s).property
  safe := candidate385_safe rest s
  frame := by
    intro r offset outside
    have other : r≠"out" := by simpa using outside
    simp only [candidate385Run]
    exact dense_frame 16384 "out" _ _ r offset (Or.inl other)

def candidate385Plan (rest : Algebra Word) : Plan (model rest) :=
  ⟨candidate385.surfaceBody, ["out"], candidate385Execution rest⟩

#axiomsClean candidate385Execution

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
