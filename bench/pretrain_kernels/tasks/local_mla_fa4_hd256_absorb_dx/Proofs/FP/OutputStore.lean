import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStoreRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.OutputStore

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 6100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

open OutputStoreTrace OutputStoreWords
open Arithmetic (withBf16Add)

private abbrev limits := WitnessInput.bounds
private abbrev reference := (Kernels.original.surfaceBody.drop 662)
private abbrev proposed := (Kernels.candidate.surfaceBody.drop 982)

private theorem reference_source : (sumCode size).surfaceBody ++ (storeCode size).surfaceBody = reference := rfl

private def rename : Renaming :=
  ⟨(Equiv.swap ("r125_z" : RegName) "r192_z").trans (Equiv.swap "r125_value" "r192_value"),
    (Equiv.swap ("vmm_7" : RegionName) "candidate_vmm_9").trans
      ((Equiv.swap ("vmm_9" : RegionName) "candidate_vmm_11").trans
        (Equiv.swap ("vadd_15" : RegionName) "candidate_vadd_23"))⟩

private theorem candidate_source :
    ProgramCorrespondence rename ((sumCode size).surfaceBody ++ (storeCode size).surfaceBody) proposed := by
  prove_reduction_correspondence

attribute [local irreducible] Kernels.original in
theorem original (rest : Algebra Word) (s : State Word) (left : s.mem "vmm_7" 0 = bf nan) :
    ∃ t, Trace (arithmetic (withBf16Add rest)) limits reference s t ∧ t.mem "out" 0 = bf nan := by
  obtain ⟨t, ran, word⟩ := OutputStoreRun.from_nan rest limits s (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) left
  exact ⟨t, pin ran reference_source, word⟩

private theorem left_input (s : State Word) : (relabel rename.symm s).mem "vmm_7" 0 = s.mem "candidate_vmm_9" 0 := rfl
private theorem right_input (s : State Word) : (relabel rename.symm s).mem "vmm_9" 0 = s.mem "candidate_vmm_11" 0 := rfl
private theorem out_result (s : State Word) : (relabel rename s).mem "out" 0 = s.mem "out" 0 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem candidate (rest : Algebra Word) (s : State Word) (left : s.mem "candidate_vmm_9" 0 = bf plus16)
    (right : s.mem "candidate_vmm_11" 0 = bf plus16) :
    ∃ t, Trace (backend (withBf16Add rest)) limits proposed s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, ran, word⟩ := OutputStoreRun.from_zero (withLog rest) (sourceBounds rename limits)
    (relabel rename.symm s) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((left_input s).trans left) ((right_input s).trans right)
  exact ⟨relabel rename t, candidate_source.transfer_trace (backend (withBf16Add rest)) limits s t ran.ran ran.safe,
    (out_result t).trans word⟩

#axiomsClean original
#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.OutputStore
