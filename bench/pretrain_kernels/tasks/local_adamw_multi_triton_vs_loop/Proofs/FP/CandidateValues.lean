import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.CandidateFirstRow

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem candidate0_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "input0" 0=Cell.mk .bf16 posZero)
    : (candidate0Execution rest s).finish.mem "candidate_vto_copy" 0=Cell.mk .real posZero := by
  simp only [candidate0Execution,candidate0Run]
  rw [dense_at 512 "candidate_vto_copy" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate0_word

theorem candidate1_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "parameter0" 0=Cell.mk .real negZero)
    : (candidate1Execution rest s).finish.mem "candidate_vfma" 0=Cell.mk .real posZero := by
  simp only [candidate1Execution,candidate1Run]
  rw [dense_at 512 "candidate_vfma" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate1_word

theorem candidate2_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "candidate_vto_copy" 0=Cell.mk .real posZero)
    : (candidate2Execution rest s).finish.mem "candidate_vsub" 0=Cell.mk .real posZero := by
  simp only [candidate2Execution,candidate2Run]
  rw [dense_at 512 "candidate_vsub" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate2_word

theorem candidate3_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "candidate_vsub" 0=Cell.mk .real posZero)
    : (candidate3Execution rest s).finish.mem "candidate_vfma_1" 0=Cell.mk .real posZero := by
  simp only [candidate3Execution,candidate3Run]
  rw [dense_at 512 "candidate_vfma_1" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate3_word

theorem candidate4_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "candidate_vto_copy" 0=Cell.mk .real posZero)
    : (candidate4Execution rest s).finish.mem "candidate_vfma_2" 0=Cell.mk .real posZero := by
  simp only [candidate4Execution,candidate4Run]
  rw [dense_at 512 "candidate_vfma_2" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate4_word

theorem candidate5_word (rest : Algebra Word) (s : State Word)
    : (candidate5Execution rest s).finish.mem "candidate_vfma_3" 0=Cell.mk .real posZero := by
  simp only [candidate5Execution,candidate5Run]
  rw [dense_at 512 "candidate_vfma_3" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate5_word

theorem candidate6_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "candidate_vfma_2" 0=Cell.mk .real posZero)
    (h1 : s.mem "candidate_vfma_3" 0=Cell.mk .real posZero)
    : (candidate6Execution rest s).finish.mem "candidate_vfma_4" 0=Cell.mk .real posZero := by
  simp only [candidate6Execution,candidate6Run]
  rw [dense_at 512 "candidate_vfma_4" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0,h1]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate6_word

theorem candidate7_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "candidate_vfma_4" 0=Cell.mk .real posZero)
    : (candidate7Execution rest s).finish.mem "candidate_vsqrt" 0=Cell.mk .real posZero := by
  simp only [candidate7Execution,candidate7Run]
  rw [dense_at 512 "candidate_vsqrt" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate7_word

theorem candidate8_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "candidate_vsqrt" 0=Cell.mk .real posZero)
    : (candidate8Execution rest s).finish.mem "candidate_vfma_5" 0=Cell.mk .real posZero := by
  simp only [candidate8Execution,candidate8Run]
  rw [dense_at 512 "candidate_vfma_5" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate8_word

theorem candidate9_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "candidate_vfma_5" 0=Cell.mk .real posZero)
    : (candidate9Execution rest s).finish.mem "candidate_vadd" 0=Cell.mk .real epsilon := by
  simp only [candidate9Execution,candidate9Run]
  rw [dense_at 512 "candidate_vadd" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate9_word

theorem candidate10_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "candidate_vfma_1" 0=Cell.mk .real posZero)
    (h1 : s.mem "candidate_vadd" 0=Cell.mk .real epsilon)
    : (candidate10Execution rest s).finish.mem "candidate_vdiv" 0=Cell.mk .real posZero := by
  simp only [candidate10Execution,candidate10Run]
  rw [dense_at 512 "candidate_vdiv" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0,h1]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate10_word

theorem candidate11_word (rest : Algebra Word) (s : State Word)
    (h0 : s.mem "candidate_vdiv" 0=Cell.mk .real posZero)
    (h1 : s.mem "candidate_vfma" 0=Cell.mk .real posZero)
    : (candidate11Execution rest s).finish.mem "candidate_vfma_6" 0=Cell.mk .real posZero := by
  simp only [candidate11Execution,candidate11Run]
  rw [dense_at 512 "candidate_vfma_6" _ _ 0 (by decide)]
  obtain ⟨hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep⟩ := literals rest none
  obtain ⟨phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep⟩ := literals rest (some .fp32)
  simp only [ofFloat,toFloat,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,Algebra.withDefaultPrecision,
    model_load,id_eq,model_cast32,model_widen,model_literal_zero,model_add,model_sub,model_mul,model_div,
    model_fp32_add,model_fp32_sub,model_fp32_mul,model_fp32_div,decimal_zero,model_literal_fp32_zero,
    model_neg,model_sqrt_zero,Cell.read_same,hd,hb1,hb2,hc,hs,hi,he,hstep,hnstep,phd,phb1,phb2,phc,phs,phi,phe,phstep,phnstep,h0,h1]
  all_goals first | rfl | (apply congrArg (fun w : Word=>Cell.mk .real w); decide +kernel)

#axiomsClean candidate11_word

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.SourceGraph
