import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientRowsSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateGradientReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientRows

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateGradientReduction (value_gradients_from_casts)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

private abbrev source := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev zeros (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => fp zero32)

attribute [local irreducible] relabel Kernels.candidate in
theorem first (rest : Algebra Word) (s : State Word)
    (grad : zeros s "candidate_vto_copy_46" 262144)
    (out : zeros s "candidate_vto_copy_47" 262144) :
    ∃ t, Trace (backend rest) limits ((source.drop 517).take 11) s t ∧
      zeros t "candidate_vsum_1" 1024 := by
  let names := CandidateGradientRowsSource.First.names
  let seed := relabel names.symm s
  have g : zeros seed "candidate_vto_copy_46" 262144 :=
    source_memory (names := names) (source := "candidate_vto_copy_46") (by decide +kernel) grad
  have o : zeros seed "candidate_vto_copy_47" 262144 :=
    source_memory (names := names) (source := "candidate_vto_copy_47") (by decide +kernel) out
  obtain ⟨t, ran, words⟩ := value_gradients_from_casts rest .first seed g o
  exact ⟨relabel names t, CandidateGradientRowsSource.First.transport (backend rest) s t ran,
    target_memory (names := names) (target := "candidate_vsum_1") (by decide +kernel) words⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem second (rest : Algebra Word) (s : State Word)
    (grad : zeros s "candidate_vto_copy_55" 262144)
    (out : zeros s "candidate_vto_copy_56" 262144) :
    ∃ t, Trace (backend rest) limits ((source.drop 626).take 11) s t ∧
      zeros t "candidate_vsum_3" 1024 := by
  let names := CandidateGradientRowsSource.Second.names
  let seed := relabel names.symm s
  have g : zeros seed "candidate_vto_copy_55" 262144 :=
    source_memory (names := names) (source := "candidate_vto_copy_55") (by decide +kernel) grad
  have o : zeros seed "candidate_vto_copy_56" 262144 :=
    source_memory (names := names) (source := "candidate_vto_copy_56") (by decide +kernel) out
  obtain ⟨t, ran, words⟩ := value_gradients_from_casts rest .second seed g o
  exact ⟨relabel names t, CandidateGradientRowsSource.Second.transport (backend rest) s t ran,
    target_memory (names := names) (target := "candidate_vsum_3") (by decide +kernel) words⟩

#axiomsClean first
#axiomsClean second
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientRows
