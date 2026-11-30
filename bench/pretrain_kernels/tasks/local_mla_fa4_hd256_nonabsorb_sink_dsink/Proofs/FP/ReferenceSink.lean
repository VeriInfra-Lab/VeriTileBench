import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.ReferenceSink

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceSink

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf oldCausalWord)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 13000000
attribute [local irreducible] Transfers

private abbrev former := local_mla_fa4_nonabsorb_sink_dsink.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds
private abbrev donor := (local_mla_fa4_nonabsorb_sink_dsink.Kernels.original.surfaceBody.drop 80).take 19
private abbrev source := (Kernels.original.surfaceBody.drop 80).take 19

private def ports : List RegionName := ["parameter7", "vmul_7", "vtriu", "vmasked_fill", "vto_copy_18"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : former r = limits r := by
  have checked : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem binding : donor = source := rfl

private theorem transfer (M : Algebra Word) : Transfers M former limits donor := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) limits source s t ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf negativeInf16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  obtain ⟨t, ran, saved, mask⟩ := local_mla_fa4_nonabsorb_sink_dsink.ReferenceSink.execute rest s sink
  have checked : Trace (backend rest) limits donor s t := ⟨ran.ran, trace _ _ _ _ (transfer _) _ ran.safe⟩
  exact ⟨t, binding ▸ checked, saved, mask⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceSink
