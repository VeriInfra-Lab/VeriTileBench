import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceTail
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceSink
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceParts

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity positiveInf16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 15000000
attribute [local irreducible] Transfers

private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.original.surfaceBody
private abbrev source := Kernels.original.surfaceBody
private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_dsink.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds

private def ports : List RegionName :=
  ["parameter7", "vmul_7", "vtriu", "vmasked_fill", "vto_copy_18",
   "input1", "vto_copy_6", "vmm_5", "vmm_3", "vbmm_2", "vadd_6", "vcat_4", "vto_copy_23", "vsoftmax",
   "vslice_backward", "vto_copy_25", "vsoftmax_backward_data", "vto_copy_26", "vsum_1", "out"]

private theorem capacity (r : RegionName) (present : r ∈ ports) : former r = limits r := by
  have matching : ports.all (fun region => decide (former region = limits region)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matching r present)

private theorem sink_source : (donor.drop 80).take 19 = (source.drop 80).take 19 := rfl
private theorem output_source : donor.drop 307 = source.drop 307 := rfl

private theorem sink_limits (M : Algebra Word) : Transfers M former limits ((donor.drop 80).take 19) := by
  prove_bound_transfer capacity

private theorem probabilities_limits (M : Algebra Word) : Transfers M former limits ((donor.drop 307).take 21) := by
  prove_bound_transfer capacity

private theorem projection_limits (M : Algebra Word) : Transfers M former limits ((donor.drop 328).take 22) := by
  prove_bound_transfer capacity

private theorem reduction_limits (M : Algebra Word) : Transfers M former limits (donor.drop 350) := by
  prove_bound_transfer capacity

private theorem layout :
    (donor.drop 307).take 21 ++ (((donor.drop 328).take 22) ++ donor.drop 350) = donor.drop 307 := rfl

private theorem output_limits (M : Algebra Word) : Transfers M former limits (donor.drop 307) :=
  layout ▸ VeriTile.Triton.FP.AbsorbCandidateBounds.append (probabilities_limits M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (projection_limits M) (reduction_limits M))

attribute [local irreducible] Kernels.original in
theorem sink (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) limits ((source.drop 80).take 19) s t ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf negativeInf16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  obtain ⟨t, ran, saved, mask⟩ := local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceSink.execute rest s input
  have verified : Trace (backend rest) limits ((donor.drop 80).take 19) s t :=
    ⟨ran.ran, trace _ _ _ _ (sink_limits _) s ran.safe⟩
  exact ⟨t, pin verified sink_source, saved, mask⟩

attribute [local irreducible] Kernels.original in
theorem output (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sinks : MemoryAs s "vto_copy_18" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (backend rest) limits (source.drop 307) s t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨t, ran, word⟩ := local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceTail.execute rest s scores sinks
  have verified : Trace (backend rest) limits (donor.drop 307) s t :=
    ⟨ran.ran, trace _ _ _ _ (output_limits _) s ran.safe⟩
  exact ⟨t, pin verified output_source, word⟩

#axiomsClean sink
#axiomsClean output
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceParts
