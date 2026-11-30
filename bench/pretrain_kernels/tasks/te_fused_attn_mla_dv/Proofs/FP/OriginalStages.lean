import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.TypedInput
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseOriginal0
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseOriginal1
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseOriginal3
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseOriginal4
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseOriginal5
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DenseOriginal7
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.OriginalReturn
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dv.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 13000000

attribute [local irreducible] original0Run in
theorem dValueOriginal0_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "vtriu") (code : original0.surfaceBody=(original0Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds original0.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "vtriu" j.val=Cell.mk .bool (decide (j.val%128 ≥ ((j.val/128)%128)+1))) ∧
      (∀ (r : RegionName) i, r≠"vtriu" → t.mem r i=s.mem r i) := by
  let t := original0Run n rest s
  have trace : Trace (selected rest) bounds original0.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,original0_safe n rest s bounds output ⟩
  exact ⟨t.val,trace,original0_cell n rest s,fun r i h=>original0_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueOriginal0_stage

attribute [local irreducible] original1Run in
theorem dValueOriginal1_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "vmasked_fill") (code : original1.surfaceBody=(original1Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds original1.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "vmasked_fill" j.val=Cell.mk .bf16 ((selected rest).cast none .bf16 .bf16 (if ((s.mem "vtriu" ((((j.val / 128) % 128) * 128) + (j.val % 128))).read .bool) then (selected rest).cast none .real .bf16 ((selected rest).literal none .real (-338953138925153547590470800371487866880.0)) else (selected rest).cast none .real .bf16 ((selected rest).literal none .real 0.0)))) ∧
      (∀ (r : RegionName) i, r≠"vmasked_fill" → t.mem r i=s.mem r i) := by
  let t := original1Run n rest s
  have trace : Trace (selected rest) bounds original1.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,original1_safe n rest s bounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,original1_cell n rest s,fun r i h=>original1_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueOriginal1_stage

attribute [local irreducible] original3Run in
theorem dValueOriginal3_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "vmul") (code : original3.surfaceBody=(original3Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds original3.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "vmul" j.val=Cell.mk .bf16 ((selected rest).cast none .bf16 .bf16 ((selected rest).binary none .bf16 .mul ((s.mem "vbmm" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16) ((selected rest).cast none .real .bf16 ((selected rest).literal none .real 0.07216878364870323))))) ∧
      (∀ (r : RegionName) i, r≠"vmul" → t.mem r i=s.mem r i) := by
  let t := original3Run n rest s
  have trace : Trace (selected rest) bounds original3.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,original3_safe n rest s bounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,original3_cell n rest s,fun r i h=>original3_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueOriginal3_stage

attribute [local irreducible] original4Run in
theorem dValueOriginal4_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "vadd") (code : original4.surfaceBody=(original4Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds original4.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "vadd" j.val=Cell.mk .bf16 ((selected rest).cast none .bf16 .bf16 ((selected rest).binary none .bf16 .add ((s.mem "vmul" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16) ((s.mem "vmasked_fill" ((((j.val / 65536) % 2) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16)))) ∧
      (∀ (r : RegionName) i, r≠"vadd" → t.mem r i=s.mem r i) := by
  let t := original4Run n rest s
  have trace : Trace (selected rest) bounds original4.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,original4_safe n rest s bounds output (by decide +kernel) (by decide +kernel)⟩
  exact ⟨t.val,trace,original4_cell n rest s,fun r i h=>original4_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueOriginal4_stage

attribute [local irreducible] original5Run in
theorem dValueOriginal5_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "vto_copy") (code : original5.surfaceBody=(original5Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds original5.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "vto_copy" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .bf16 .real ((s.mem "vadd" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"vto_copy" → t.mem r i=s.mem r i) := by
  let t := original5Run n rest s
  have trace : Trace (selected rest) bounds original5.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,original5_safe n rest s bounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,original5_cell n rest s,fun r i h=>original5_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueOriginal5_stage

attribute [local irreducible] original7Run in
theorem dValueOriginal7_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "vto_copy_1") (code : original7.surfaceBody=(original7Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds original7.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "vto_copy_1" j.val=Cell.mk .bf16 ((selected rest).cast none .real .bf16 ((s.mem "vsoftmax" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real))) ∧
      (∀ (r : RegionName) i, r≠"vto_copy_1" → t.mem r i=s.mem r i) := by
  let t := original7Run n rest s
  have trace : Trace (selected rest) bounds original7.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,original7_safe n rest s bounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,original7_cell n rest s,fun r i h=>original7_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueOriginal7_stage

attribute [local irreducible] valueOriginal9Run in
theorem dValueOriginal9_stage (rest : Algebra Carrier) (s : State Carrier) (n : Nat)
    (output : n ≤ bounds "out") (code : valueOriginal9.surfaceBody=(valueOriginal9Width n).surfaceBody) :
    ∃ t, Trace (selected rest) bounds valueOriginal9.surfaceBody s t ∧
      (∀ j : Fin n, t.mem "out" j.val=Cell.mk .bf16 (((s.mem "vbmm_2" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16))) ∧
      (∀ (r : RegionName) i, r≠"out" → t.mem r i=s.mem r i) := by
  let t := valueOriginal9Run n rest s
  have trace : Trace (selected rest) bounds valueOriginal9.surfaceBody s t.val := by
    rw [code]
    exact ⟨t.property,valueOriginal9_safe n rest s bounds output (by decide +kernel)⟩
  exact ⟨t.val,trace,valueOriginal9_cell n rest s,fun r i h=>valueOriginal9_frame n rest s r i (Or.inl h)⟩

#axiomsClean dValueOriginal9_stage

end
end VeriTile.Triton.FP.TEMlaPair.Forward
