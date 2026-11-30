import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceAdjointSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceAdjointSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceWeightDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceStore
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceAttentionAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceHeadPack

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceFinal

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 18000000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count
private abbrev nan := bf (FP.Value.qNaN .bf16)

private theorem layout : chunk 411 45 ++ (chunk 456 5 ++ (chunk 461 8 ++ chunk 469 4)) = body.drop 411 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (words : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (backend rest) limits (body.drop 411) s t ∧ t.mem "out" 0 = nan := by
  let M := backend rest
  let n := ReferenceAdjointSource.names
  have atSource : (relabel n.symm s).mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem n.symm s "vsoftmax" 0).trans words
  obtain ⟨a, adjoint, score⟩ := local_mla_fa4_absorb_varlen_wgrad.ReferenceAttentionAdjoint.execute rest (relabel n.symm s) atSource
  obtain ⟨b, pack, ready⟩ := local_mla_fa4_absorb_varlen_wgrad.ReferenceHeadPack.execute rest a score
  have first := ReferenceAdjointSource.Part1.execute M s a adjoint
  have packRun := ReferenceAdjointSource.Part2.execute M (relabel n a) b ((relabel_inverse n.symm a).symm ▸ pack)
  have packed : (relabel n b).mem "vcat_8" 0 = nan :=
    (relabel_mem n b "vcat_8" 0).trans ready
  obtain ⟨c, dot, readback⟩ := ReferenceWeightDot.execute rest (relabel n b) packed
  obtain ⟨t, store, final⟩ := ReferenceStore.execute rest c readback
  exact ⟨t, pin (first.concat (packRun.concat (dot.concat store))) layout, final⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceFinal
