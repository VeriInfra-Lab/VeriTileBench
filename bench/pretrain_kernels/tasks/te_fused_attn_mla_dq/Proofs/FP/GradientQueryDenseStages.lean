import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientDenseQueryoriginal13
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientDenseQuerycandidate13
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientDenseQuerycandidate14
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 13000000

attribute [local irreducible] queryOriginal13Run in
theorem queryOriginal13_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "out") (code : queryOriginal13.surfaceBody=(queryOriginal13Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds queryOriginal13.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "out" j.val=Cell.mk .bf16 (((s.mem "vbmm_3" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"out" → t.mem r i=s.mem r i) := by
  let t := queryOriginal13Run n rest s
  have trace : Trace (selected rest) gradientBounds queryOriginal13.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,queryOriginal13_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,queryOriginal13_cell n rest s,fun r i h=>queryOriginal13_frame n rest s r i (Or.inl h)⟩

#axiomsClean queryOriginal13_stage

attribute [local irreducible] queryCandidate13Run in
theorem queryCandidate13_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "candidate_vto_copy_4") (code : queryCandidate13.surfaceBody=(queryCandidate13Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds queryCandidate13.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vto_copy_4" j.val=Cell.mk .bf16 ((selected rest).cast none .real .bf16 ((s.mem "candidate_vbmm_3" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192))).read .real))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vto_copy_4" → t.mem r i=s.mem r i) := by
  let t := queryCandidate13Run n rest s
  have trace : Trace (selected rest) gradientBounds queryCandidate13.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,queryCandidate13_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,queryCandidate13_cell n rest s,fun r i h=>queryCandidate13_frame n rest s r i (Or.inl h)⟩

#axiomsClean queryCandidate13_stage

attribute [local irreducible] queryCandidate14Run in
theorem queryCandidate14_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "out") (code : queryCandidate14.surfaceBody=(queryCandidate14Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds queryCandidate14.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "out" j.val=Cell.mk .bf16 (((s.mem "candidate_vto_copy_4" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"out" → t.mem r i=s.mem r i) := by
  let t := queryCandidate14Run n rest s
  have trace : Trace (selected rest) gradientBounds queryCandidate14.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,queryCandidate14_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,queryCandidate14_cell n rest s,fun r i h=>queryCandidate14_frame n rest s r i (Or.inl h)⟩

#axiomsClean queryCandidate14_stage

end
end VeriTile.Triton.FP.TEMlaPair.Forward
