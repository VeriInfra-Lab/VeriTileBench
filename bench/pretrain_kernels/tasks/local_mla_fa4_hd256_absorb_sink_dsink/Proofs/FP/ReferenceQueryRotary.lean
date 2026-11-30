import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotaryExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceQueryRotary

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd
open RotaryExecution (originalLayout original_fits)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
attribute [local irreducible] Transfers

private abbrev former := ProjectionPrefix.bounds
private abbrev limits := WitnessInput.bounds
private abbrev target := (Kernels.original.surfaceBody.drop 213).take 35
private abbrev code := RotaryExecution.QueryDifference.code originalLayout ++
  RotaryExecution.QueryConcatenation.code originalLayout

private theorem binding : code = target := rfl

private def ports : List RegionName :=
  ["vadd_4", "vcat", "vmm_1", "vmul_12", "vmul_13",
   "vmul_14", "vmul_15", "vsub"]

private theorem capacity (r : RegionName) (member : r ∈ ports) : former r = limits r := by
  have matching : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp matching r member)

private theorem difference_limits (M : Algebra Word) :
    Transfers M former limits (RotaryExecution.QueryDifference.code originalLayout) := by
  prove_bound_transfer capacity

private theorem concat_limits (M : Algebra Word) :
    Transfers M former limits (RotaryExecution.QueryConcatenation.code originalLayout) := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (query : ReferenceQuery.Query s) :
    ∃ t, Trace (SinkPreparation.model rest) limits target s t ∧
      MemoryAs t "vcat" 131072 (fun _ => bf plus16) := by
  obtain ⟨a, first, diff, saved⟩ :=
    RotaryExecution.QueryDifference.execute originalLayout rest s original_fits.queryDifference query
  have input := KeyNormalization.retain_words saved (by decide +kernel) query
  obtain ⟨t, last, word, _⟩ :=
    RotaryExecution.QueryConcatenation.execute originalLayout rest a original_fits.queryConcat input diff
  have ran := first.concat last
  have safe := trace (SinkPreparation.model rest) former limits code
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (difference_limits _) (concat_limits _)) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ binding, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceQueryRotary
