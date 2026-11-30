import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateGradientOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateOutput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 17000000
attribute [local irreducible] Transfers

private abbrev donor := local_mla_fa4_absorb_sink_dsink.SourceLayout.candidate.drop 560
private abbrev target := Kernels.candidate.surfaceBody.drop 560
private abbrev former := local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev limits := WitnessInput.bounds

private theorem binding : donor = target := rfl

private def ports : List RegionName :=
  ["candidate_vneg", "candidate_vadd_14", "candidate_vneg_1",
    "candidate_vadd_15", "candidate_vto_copy_61", "out"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : former r = limits r := by
  have checked : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bounded (M : Algebra Word) : Transfers M former limits donor := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate in
theorem execute (M : Algebra Word) (s : State Word)
    (first : s.mem "candidate_vneg" 0 = fp zero32.neg)
    (second : s.mem "candidate_vneg_1" 0 = fp zero32.neg) :
    ∃ t, Trace (model M) limits target s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, ran, word⟩ := local_mla_fa4_absorb_sink_dsink.CandidateGradientOutput.observed
    M s zero32.neg zero32.neg first second
  have safe := trace (model M) former limits donor (bounded _) s ran.safe
  have observed : FP.cast .bf16 .ieeeValue
      (FP.add .ieeeValue (FP.add .ieeeValue zero32.neg zero32) zero32.neg) = plus16 := by
    decide +kernel
  exact ⟨t, pin ⟨ran.ran, safe⟩ binding, word.trans (congrArg bf observed)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateOutput
