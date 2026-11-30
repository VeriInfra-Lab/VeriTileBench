import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.OriginalFirstRow

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem original0_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "input0" 0=Cell.mk .bf16 posZero)
    : (original0Execution rest s).finish.mem "vto_copy" 0=Cell.mk .real posZero := by
  simp only [original0Execution,original0Run]
  rw [dense_at 512 "vto_copy" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean original0_word

theorem original1_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "parameter0" 0=Cell.mk .real negZero)
    : (original1Execution rest s).finish.mem "vmul" 0=Cell.mk .real negZero := by
  simp only [original1Execution,original1Run]
  rw [dense_at 512 "vmul" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean original1_word

theorem original2_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "vto_copy" 0=Cell.mk .real posZero)
    : (original2Execution rest s).finish.mem "vlerp" 0=Cell.mk .real posZero := by
  simp only [original2Execution,original2Run]
  rw [dense_at 512 "vlerp" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean original2_word

theorem original3_word (rest : Algebra Word) (s : State Word)
    : (original3Execution rest s).finish.mem "vmul_1" 0=Cell.mk .real posZero := by
  simp only [original3Execution,original3Run]
  rw [dense_at 512 "vmul_1" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean original3_word

theorem original4_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "vmul_1" 0=Cell.mk .real posZero)
    (h1 : s.mem "vto_copy" 0=Cell.mk .real posZero)
    : (original4Execution rest s).finish.mem "vaddcmul" 0=Cell.mk .real posZero := by
  simp only [original4Execution,original4Run]
  rw [dense_at 512 "vaddcmul" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0,h1]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean original4_word

theorem original5_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "vaddcmul" 0=Cell.mk .real posZero)
    : (original5Execution rest s).finish.mem "vsqrt" 0=Cell.mk .real posZero := by
  simp only [original5Execution,original5Run]
  rw [dense_at 512 "vsqrt" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean original5_word

theorem original6_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "vsqrt" 0=Cell.mk .real posZero)
    : (original6Execution rest s).finish.mem "vdiv" 0=Cell.mk .real posZero := by
  simp only [original6Execution,original6Run]
  rw [dense_at 512 "vdiv" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean original6_word

theorem original7_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "vdiv" 0=Cell.mk .real posZero)
    : (original7Execution rest s).finish.mem "vadd" 0=Cell.mk .real epsilon := by
  simp only [original7Execution,original7Run]
  rw [dense_at 512 "vadd" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean original7_word

theorem original8_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "vmul" 0=Cell.mk .real negZero)
    (h1 : s.mem "vlerp" 0=Cell.mk .real posZero)
    (h2 : s.mem "vadd" 0=Cell.mk .real epsilon)
    : (original8Execution rest s).finish.mem "vaddcdiv" 0=Cell.mk .real negZero := by
  simp only [original8Execution,original8Run]
  rw [dense_at 512 "vaddcdiv" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0,h1,h2]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean original8_word

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
