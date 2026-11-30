import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCore
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate0
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate1
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate3
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate4
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate5
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseCandidate7
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 13000000

attribute [local irreducible] candidate0Run in
theorem gradientCandidate0_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "candidate_vto_copy") (code : candidate0.surfaceBody=(candidate0Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds candidate0.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vto_copy" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .bf16 .real ((s.mem "input0" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vto_copy" → t.mem r i=s.mem r i) := by
  let t := candidate0Run n rest s
  have trace : Trace (selected rest) gradientBounds candidate0.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate0_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,candidate0_cell n rest s,fun r i h=>candidate0_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientCandidate0_stage

attribute [local irreducible] candidate1Run in
theorem gradientCandidate1_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "candidate_vto_copy_1") (code : candidate1.surfaceBody=(candidate1Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds candidate1.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vto_copy_1" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .bf16 .real ((s.mem "input1" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vto_copy_1" → t.mem r i=s.mem r i) := by
  let t := candidate1Run n rest s
  have trace : Trace (selected rest) gradientBounds candidate1.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate1_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,candidate1_cell n rest s,fun r i h=>candidate1_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientCandidate1_stage

attribute [local irreducible] candidate3Run in
theorem gradientCandidate3_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "candidate_vmul") (code : candidate3.surfaceBody=(candidate3Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds candidate3.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vmul" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .real .real ((selected rest).binary (some .fp32) .real .mul ((s.mem "candidate_vbmm" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real) ((selected rest).literal (some .fp32) .real 0.07216878364870323)))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vmul" → t.mem r i=s.mem r i) := by
  let t := candidate3Run n rest s
  have trace : Trace (selected rest) gradientBounds candidate3.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate3_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,candidate3_cell n rest s,fun r i h=>candidate3_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientCandidate3_stage

attribute [local irreducible] candidate4Run in
theorem gradientCandidate4_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "candidate_vgt") (code : candidate4.surfaceBody=(candidate4Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds candidate4.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vgt" j.val=Cell.mk .bool (decide (((j.val : Int)%128) > ((j.val : Int)/128)%128))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vgt" → t.mem r i=s.mem r i) := by
  let t := candidate4Run n rest s
  have trace : Trace (selected rest) gradientBounds candidate4.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate4_safe n rest s gradientBounds output ⟩
  exact ⟨t.val,trace,candidate4_cell n rest s,fun r i h=>candidate4_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientCandidate4_stage

attribute [local irreducible] candidate5Run in
theorem gradientCandidate5_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "candidate_vmasked_fill") (code : candidate5.surfaceBody=(candidate5Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds candidate5.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vmasked_fill" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .real .real (if ((s.mem "candidate_vgt" ((((j.val / 128) % 128) * 128) + (j.val % 128))).read .bool) then (selected rest).negInf else ((s.mem "candidate_vmul" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real)))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vmasked_fill" → t.mem r i=s.mem r i) := by
  let t := candidate5Run n rest s
  have trace : Trace (selected rest) gradientBounds candidate5.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,candidate5_safe n rest s gradientBounds output (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val,trace,candidate5_cell n rest s,fun r i h=>candidate5_frame n rest s r i (Or.inl h)⟩

#axiomsClean gradientCandidate5_stage


end
end VeriTile.Triton.FP.TEMlaPair.Forward
