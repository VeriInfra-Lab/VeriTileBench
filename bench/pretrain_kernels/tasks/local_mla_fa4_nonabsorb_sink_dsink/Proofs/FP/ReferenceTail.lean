import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.ReferenceTail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18500000
attribute [local irreducible] Transfers

private abbrev oldBounds := BufferBounds.bounds
private abbrev newBounds := WitnessInput.bounds
private abbrev donor := SourceLayout.original
private abbrev source := Kernels.original.surfaceBody

private def ports : List RegionName :=
  ["input1", "out", "vadd_6", "vbmm_2", "vcat_4", "vmm_3", "vmm_5", "vslice_backward",
   "vsoftmax", "vsoftmax_backward_data", "vsum_1", "vto_copy_18", "vto_copy_23",
   "vto_copy_25", "vto_copy_26", "vto_copy_6"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : oldBounds r = newBounds r := by
  have checked : ports.all (fun p => decide (oldBounds p = newBounds p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem exact_source : donor.drop 307 = source.drop 307 := rfl

private theorem partition :
    (donor.drop 307).take 21 ++ ((donor.drop 328).take 22 ++ donor.drop 350) = donor.drop 307 := rfl

private theorem normalization (M : Algebra Word) : Transfers M oldBounds newBounds ((donor.drop 307).take 21) := by
  prove_bound_transfer capacity

private theorem projection (M : Algebra Word) : Transfers M oldBounds newBounds ((donor.drop 328).take 22) := by
  prove_bound_transfer capacity

private theorem gradient (M : Algebra Word) : Transfers M oldBounds newBounds (donor.drop 350) := by
  prove_bound_transfer capacity

private theorem transfer (M : Algebra Word) : Transfers M oldBounds newBounds (donor.drop 307) :=
  partition ▸ VeriTile.Triton.FP.AbsorbCandidateBounds.append (normalization M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (projection M) (gradient M))

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sink : MemoryAs s "vto_copy_18" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (ReferenceOutput.backend rest) newBounds (source.drop 307) s t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨t, ran, result⟩ := ReferenceOutput.execute rest s scores sink
  have safe := trace (ReferenceOutput.backend rest) oldBounds newBounds _ (transfer _) s ran.safe
  have exactRun : Trace (ReferenceOutput.backend rest) newBounds (donor.drop 307) s t := ⟨ran.ran, safe⟩
  exact ⟨t, exact_source ▸ exactRun, result⟩

#axiomsClean exact_source
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.ReferenceTail
