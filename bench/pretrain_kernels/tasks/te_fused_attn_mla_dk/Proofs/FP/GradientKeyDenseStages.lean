import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.Proofs.FP.GradientDenseKeyoriginal13
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.Proofs.FP.GradientDenseKeycandidate13
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.Proofs.FP.GradientDenseKeycandidate14
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 13000000

attribute [local irreducible] keyOriginal13Run in
theorem keyOriginal13_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "out") (code : keyOriginal13.surfaceBody=(keyOriginal13Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds keyOriginal13.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "out" j.val=Cell.mk .bf16 (((s.mem "vbmm_3" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + ((j.val % 192) * 128) + ((j.val / 192) % 128))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"out" → t.mem r i=s.mem r i) := by
  let t := keyOriginal13Run n rest s
  have trace : Trace (selected rest) gradientBounds keyOriginal13.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,keyOriginal13_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,keyOriginal13_cell n rest s,fun r i h=>keyOriginal13_frame n rest s r i (Or.inl h)⟩

#axiomsClean keyOriginal13_stage

attribute [local irreducible] keyCandidate13Run in
theorem keyCandidate13_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "candidate_vto_copy_4") (code : keyCandidate13.surfaceBody=(keyCandidate13Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds keyCandidate13.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "candidate_vto_copy_4" j.val=Cell.mk .bf16 ((selected rest).cast none .real .bf16 ((s.mem "candidate_vbmm_3" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + ((j.val % 192) * 128) + ((j.val / 192) % 128))).read .real))) ∧
      (∀ (r : RegionName) i, r≠"candidate_vto_copy_4" → t.mem r i=s.mem r i) := by
  let t := keyCandidate13Run n rest s
  have trace : Trace (selected rest) gradientBounds keyCandidate13.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,keyCandidate13_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,keyCandidate13_cell n rest s,fun r i h=>keyCandidate13_frame n rest s r i (Or.inl h)⟩

#axiomsClean keyCandidate13_stage

attribute [local irreducible] keyCandidate14Run in
theorem keyCandidate14_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ gradientBounds "out") (code : keyCandidate14.surfaceBody=(keyCandidate14Width n).surfaceBody) :
    ∃ t, Trace (selected rest) gradientBounds keyCandidate14.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "out" j.val=Cell.mk .bf16 (((s.mem "candidate_vto_copy_4" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"out" → t.mem r i=s.mem r i) := by
  let t := keyCandidate14Run n rest s
  have trace : Trace (selected rest) gradientBounds keyCandidate14.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,keyCandidate14_safe n rest s gradientBounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,keyCandidate14_cell n rest s,fun r i h=>keyCandidate14_frame n rest s r i (Or.inl h)⟩

#axiomsClean keyCandidate14_stage

end
end VeriTile.Triton.FP.TEMlaPair.Forward
