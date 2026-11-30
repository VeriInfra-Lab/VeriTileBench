import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceBackwardBridge
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceSoftmaxAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceTailScale
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceHeadDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceAttentionAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 10000000
attribute [local irreducible] Transfers

private abbrev original := local_mla_fa4_absorb_varlen_dx.Kernels.original.surfaceBody
private abbrev current := Kernels.original.surfaceBody
private abbrev oldBounds := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
private abbrev limits := BufferBounds.bounds
private abbrev slice (p : List ComputeStmt) (offset count : Nat) := (p.drop offset).take count
private abbrev nan := bf (FP.Value.qNaN .bf16)

private def ports : List RegionName :=
  ["1024", "128", "131072", "16384", "192", "2048", "24576", "256", "512", "8", "input1", "vbmm_2", "vbmm_3", "vbmm_4", "vcat_6", "vmm_3", "vmm_5", "vmul_22", "vsoftmax", "vsoftmax_backward_data", "vto_copy_23", "vto_copy_24", "vto_copy_25", "vto_copy_6"]

private def moved : List (RegionName × RegionName) :=
  [("vto_copy_23", "vto_copy_24"), ("vto_copy_24", "vto_copy_25"),
    ("vto_copy_25", "vto_copy_26"), ("vto_copy_26", "vto_copy_23")]

private def names : Renaming :=
  ⟨Equiv.refl _, local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence moved
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    oldBounds r = sourceBounds names limits r := by
  have good : ports.all (fun r => decide (oldBounds r = sourceBounds names limits r)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp good r member)

private theorem bind_join {a b c d : List ComputeStmt} (x : ProgramCorrespondence names a b)
    (y : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction x with
  | empty => exact y
  | cons head _ ih => exact .cons head ih

private theorem bind0 : ProgramCorrespondence names (slice original 411 16) (slice current 411 16) := by
  prove_gradient_correspondence

private theorem bound0 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names limits) (slice original 411 16) := by
  prove_bound_transfer capacity

private theorem bind1 : ProgramCorrespondence names (slice original 427 15) (slice current 427 15) := by
  prove_gradient_correspondence

private theorem bound1 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names limits) (slice original 427 15) := by
  prove_bound_transfer capacity

private theorem bind2 : ProgramCorrespondence names (slice original 442 14) (slice current 442 14) := by
  prove_gradient_correspondence

private theorem bound2 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names limits) (slice original 442 14) := by
  prove_bound_transfer capacity

private theorem source_layout :
    slice original 411 16 ++ (slice original 427 15 ++ slice original 442 14) = slice original 411 45 := rfl

private theorem target_layout :
    slice current 411 16 ++ (slice current 427 15 ++ slice current 442 14) = slice current 411 45 := rfl

private theorem binding : ProgramCorrespondence names (slice original 411 45) (slice current 411 45) :=
  source_layout ▸ target_layout ▸ bind_join bind0 (bind_join bind1 bind2)

private theorem capacities (M : Algebra Word) : Transfers M oldBounds (sourceBounds names limits) (slice original 411 45) :=
  source_layout ▸ append (bound0 M) (append (bound1 M) (bound2 M))

private theorem chain :
    slice original 411 21 ++ (slice original 432 15 ++ (slice original 447 5 ++ slice original 452 4)) =
    slice original 411 45 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (probabilities : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (backend rest) limits (slice current 411 45) s t ∧ t.mem "vbmm_4" 0 = nan := by
  let seed := relabel names.symm s
  have sourceWord := relabel_mem names.symm s "vsoftmax" 0
  rw [show names.symm.regions "vsoftmax" = "vsoftmax" by decide +kernel] at sourceWord
  have word : seed.mem "vsoftmax" 0 = fp nan32 := sourceWord.trans probabilities
  obtain ⟨a, bridge, same⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceBackwardBridge.execute rest seed word
  obtain ⟨b, softmax, derivative⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceSoftmaxAdjoint.execute rest a same
  obtain ⟨c, scale, weighted⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceTailScale.execute rest b derivative
  obtain ⟨t, heads, observed⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceHeadDot.execute (primitive rest) c weighted
  have checked := pin (bridge.concat (softmax.concat (scale.concat heads))) chain
  have safe := trace (backend rest) oldBounds (sourceBounds names limits) _ (capacities (backend rest)) seed checked.safe
  have sameWord := relabel_mem names t "vbmm_4" 0
  rw [show names.regions "vbmm_4" = "vbmm_4" by decide +kernel] at sameWord
  exact ⟨relabel names t, binding.transfer_trace (backend rest) limits s t checked.ran safe, sameWord.trans observed⟩

#axiomsClean binding
#axiomsClean capacities
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceAttentionAdjoint
