import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientDenseGradientoriginal8
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientDenseGradientoriginal10
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientDenseGradientoriginal11
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientDenseGradientcandidate8
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientDenseGradientcandidate10
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientDenseGradientcandidate11
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 13000000

attribute [local irreducible] gradientOriginal8Run in
theorem gradientOriginal8_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "vto_copy_2") (code : gradientOriginal8.surfaceBody=(gradientOriginal8Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds gradientOriginal8.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "vto_copy_2" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .bf16 .real ((s.mem "vbmm_2" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"vto_copy_2" → t.mem r i=s.mem r i) := by
  let t := gradientOriginal8Run n rest s
  have trace : Trace (selected rest) gradientBounds gradientOriginal8.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,gradientOriginal8_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,gradientOriginal8_cell n rest s,fun r i h=>gradientOriginal8_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientOriginal8_stage

attribute [local irreducible] gradientOriginal10Run in
theorem gradientOriginal10_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "vto_copy_3") (code : gradientOriginal10.surfaceBody=(gradientOriginal10Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds gradientOriginal10.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "vto_copy_3" j.val=Cell.mk .bf16 ((selected rest).cast none .real .bf16 ((s.mem "vsoftmax_backward_data" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real))) ∧
      (∀ (r : RegionName) i, r≠"vto_copy_3" → t.mem r i=s.mem r i) := by
  let t := gradientOriginal10Run n rest s
  have trace : Trace (selected rest) gradientBounds gradientOriginal10.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,gradientOriginal10_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,gradientOriginal10_cell n rest s,fun r i h=>gradientOriginal10_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientOriginal10_stage

attribute [local irreducible] gradientOriginal11Run in
theorem gradientOriginal11_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "vmul_1") (code : gradientOriginal11.surfaceBody=(gradientOriginal11Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds gradientOriginal11.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "vmul_1" j.val=Cell.mk .bf16 ((selected rest).cast none .bf16 .bf16 ((selected rest).binary none .bf16 .mul ((s.mem "vto_copy_3" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16) ((selected rest).cast none .real .bf16 ((selected rest).literal none .real 0.07216878364870323))))) ∧
      (∀ (r : RegionName) i, r≠"vmul_1" → t.mem r i=s.mem r i) := by
  let t := gradientOriginal11Run n rest s
  have trace : Trace (selected rest) gradientBounds gradientOriginal11.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,gradientOriginal11_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,gradientOriginal11_cell n rest s,fun r i h=>gradientOriginal11_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientOriginal11_stage

attribute [local irreducible] gradientCandidate8Run in
theorem gradientCandidate8_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "candidate_vto_copy_3") (code : gradientCandidate8.surfaceBody=(gradientCandidate8Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds gradientCandidate8.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vto_copy_3" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .bf16 .real ((s.mem "candidate_vbmm_2" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vto_copy_3" → t.mem r i=s.mem r i) := by
  let t := gradientCandidate8Run n rest s
  have trace : Trace (selected rest) gradientBounds gradientCandidate8.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,gradientCandidate8_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,gradientCandidate8_cell n rest s,fun r i h=>gradientCandidate8_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientCandidate8_stage

attribute [local irreducible] gradientCandidate10Run in
theorem gradientCandidate10_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "candidate_vmasked_fill_1") (code : gradientCandidate10.surfaceBody=(gradientCandidate10Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds gradientCandidate10.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vmasked_fill_1" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .real .real (if ((s.mem "candidate_vgt" ((((j.val / 128) % 128) * 128) + (j.val % 128))).read .bool) then (selected rest).literal (some .fp32) .real 0.0 else ((s.mem "candidate_vsoftmax_backward_data" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real)))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vmasked_fill_1" → t.mem r i=s.mem r i) := by
  let t := gradientCandidate10Run n rest s
  have trace : Trace (selected rest) gradientBounds gradientCandidate10.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,gradientCandidate10_safe n rest s gradientBounds output (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val,trace,gradientCandidate10_cell n rest s,fun r i h=>gradientCandidate10_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientCandidate10_stage

attribute [local irreducible] gradientCandidate11Run in
theorem gradientCandidate11_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "candidate_vmul_1") (code : gradientCandidate11.surfaceBody=(gradientCandidate11Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds gradientCandidate11.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vmul_1" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .real .real ((selected rest).binary (some .fp32) .real .mul ((s.mem "candidate_vmasked_fill_1" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real) ((selected rest).literal (some .fp32) .real 0.07216878364870323)))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vmul_1" → t.mem r i=s.mem r i) := by
  let t := gradientCandidate11Run n rest s
  have trace : Trace (selected rest) gradientBounds gradientCandidate11.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,gradientCandidate11_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,gradientCandidate11_cell n rest s,fun r i h=>gradientCandidate11_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientCandidate11_stage

end
end VeriTile.Triton.FP.TEMlaPair.Forward
