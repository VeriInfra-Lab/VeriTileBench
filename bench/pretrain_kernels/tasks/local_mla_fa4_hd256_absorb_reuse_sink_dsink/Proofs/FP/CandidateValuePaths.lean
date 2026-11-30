import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValuePaths
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateValuePaths

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
attribute [local irreducible] Transfers

private abbrev fromBody := local_mla_fa4_absorb_reuse_sink_dsink.Kernels.candidate.surfaceBody
private abbrev actualBody := Kernels.candidate.surfaceBody
private abbrev former := local_mla_fa4_absorb_reuse_sink_dsink.ReferenceTransport.bounds
private abbrev limits := WitnessInput.bounds
abbrev rowWord := local_mla_fa4_absorb_reuse_sink_dsink.CandidateValueDots.rowWord

namespace first

private abbrev oldCode := (fromBody.drop 350).take 13
private abbrev code := (actualBody.drop 350).take 13

private theorem binding : oldCode = code := rfl

private def ports : List RegionName :=
  ["candidate_vsoftmax", "candidate_vto_copy_28", "candidate_vto_copy_22", "candidate_vmm_4"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : former r = limits r := by
  have checked : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bounded (M : Algebra Word) : Transfers M former limits oldCode := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (probabilities : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell)
    (latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf keyLatent)) :
    ∃ t, Trace (model rest) limits code s t ∧
      MemoryAs t "candidate_vmm_4" 524288 (fun i => bf (rowWord i)) := by
  obtain ⟨t, ran, words⟩ := local_mla_fa4_absorb_reuse_sink_dsink.CandidateValuePaths.first rest s probabilities latent
  have safe := trace (model rest) former limits oldCode (bounded _) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ binding, words⟩

#axiomsClean execute
end first

namespace second

private abbrev oldCode := (fromBody.drop 454).take 13
private abbrev code := (actualBody.drop 454).take 13

private theorem binding : oldCode = code := rfl

private def ports : List RegionName :=
  ["candidate_vsoftmax_1", "candidate_vto_copy_34", "candidate_vto_copy_22", "candidate_vmm_6"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : former r = limits r := by
  have checked : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bounded (M : Algebra Word) : Transfers M former limits oldCode := by
  prove_bound_transfer capacity

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (probabilities : MemoryAs s "candidate_vsoftmax_1" 132096 probabilityCell)
    (latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf keyLatent)) :
    ∃ t, Trace (model rest) limits code s t ∧
      MemoryAs t "candidate_vmm_6" 524288 (fun i => bf (rowWord i)) := by
  obtain ⟨t, ran, words⟩ := local_mla_fa4_absorb_reuse_sink_dsink.CandidateValuePaths.second rest s probabilities latent
  have safe := trace (model rest) former limits oldCode (bounded _) s ran.safe
  exact ⟨t, pin ⟨ran.ran, safe⟩ binding, words⟩

#axiomsClean execute
end second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateValuePaths
