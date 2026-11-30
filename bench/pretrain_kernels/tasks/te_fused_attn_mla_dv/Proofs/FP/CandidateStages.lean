import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.TypedInput
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate0
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate1
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate3
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate4
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate5
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate7
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.CandidateReturn
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dv.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 13000000

attribute [local irreducible] candidate0Run in
theorem dValueCandidate0_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "candidate_vto_copy") (code : candidate0.surfaceBody=(candidate0Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds candidate0.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vto_copy" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .bf16 .real ((s.mem "input0" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vto_copy" → t.mem r i=s.mem r i) := by
  let t := candidate0Run n rest s
  have trace : Trace (selected rest) bounds candidate0.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate0_safe n rest s bounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,candidate0_cell n rest s,fun r i h=>candidate0_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueCandidate0_stage

attribute [local irreducible] candidate1Run in
theorem dValueCandidate1_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "candidate_vto_copy_1") (code : candidate1.surfaceBody=(candidate1Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds candidate1.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vto_copy_1" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .bf16 .real ((s.mem "input1" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vto_copy_1" → t.mem r i=s.mem r i) := by
  let t := candidate1Run n rest s
  have trace : Trace (selected rest) bounds candidate1.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate1_safe n rest s bounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,candidate1_cell n rest s,fun r i h=>candidate1_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueCandidate1_stage

attribute [local irreducible] candidate3Run in
theorem dValueCandidate3_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "candidate_vmul") (code : candidate3.surfaceBody=(candidate3Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds candidate3.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vmul" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .real .real ((selected rest).binary (some .fp32) .real .mul ((s.mem "candidate_vbmm" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real) ((selected rest).literal (some .fp32) .real 0.07216878364870323)))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vmul" → t.mem r i=s.mem r i) := by
  let t := candidate3Run n rest s
  have trace : Trace (selected rest) bounds candidate3.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate3_safe n rest s bounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,candidate3_cell n rest s,fun r i h=>candidate3_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueCandidate3_stage

attribute [local irreducible] candidate4Run in
theorem dValueCandidate4_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "candidate_vgt") (code : candidate4.surfaceBody=(candidate4Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds candidate4.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vgt" j.val=Cell.mk .bool (decide (((j.val : Int)%128) > ((j.val : Int)/128)%128))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vgt" → t.mem r i=s.mem r i) := by
  let t := candidate4Run n rest s
  have trace : Trace (selected rest) bounds candidate4.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate4_safe n rest s bounds output ⟩
  exact ⟨t.val,trace,candidate4_cell n rest s,fun r i h=>candidate4_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueCandidate4_stage

attribute [local irreducible] candidate5Run in
theorem dValueCandidate5_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "candidate_vmasked_fill") (code : candidate5.surfaceBody=(candidate5Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds candidate5.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vmasked_fill" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .real .real (if ((s.mem "candidate_vgt" ((((j.val / 128) % 128) * 128) + (j.val % 128))).read .bool) then (selected rest).negInf else ((s.mem "candidate_vmul" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real)))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vmasked_fill" → t.mem r i=s.mem r i) := by
  let t := candidate5Run n rest s
  have trace : Trace (selected rest) bounds candidate5.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate5_safe n rest s bounds output (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val,trace,candidate5_cell n rest s,fun r i h=>candidate5_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueCandidate5_stage

attribute [local irreducible] candidate7Run in
theorem dValueCandidate7_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "candidate_vto_copy_2") (code : candidate7.surfaceBody=(candidate7Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds candidate7.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vto_copy_2" j.val=Cell.mk .bf16 ((selected rest).cast none .real .bf16 ((s.mem "candidate_vsoftmax" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vto_copy_2" → t.mem r i=s.mem r i) := by
  let t := candidate7Run n rest s
  have trace : Trace (selected rest) bounds candidate7.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate7_safe n rest s bounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,candidate7_cell n rest s,fun r i h=>candidate7_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueCandidate7_stage

attribute [local irreducible] valueCandidate9Run in
theorem dValueCandidate9_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "out") (code : valueCandidate9.surfaceBody=(valueCandidate9Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds valueCandidate9.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "out" j.val=Cell.mk .bf16 (((s.mem "candidate_vbmm_2" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"out" → t.mem r i=s.mem r i) := by
  let t := valueCandidate9Run n rest s
  have trace : Trace (selected rest) bounds valueCandidate9.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,valueCandidate9_safe n rest s bounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,valueCandidate9_cell n rest s,fun r i h=>valueCandidate9_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueCandidate9_stage

end
end VeriTile.Triton.FP.TEMlaPair.Forward
