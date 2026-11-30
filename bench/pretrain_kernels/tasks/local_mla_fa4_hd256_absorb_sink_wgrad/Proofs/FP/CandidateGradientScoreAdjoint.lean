import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateZeroPlaneDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientScoreAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp witnessRest)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores (widthCandidate55_exact)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev candidate := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev Zeros (s : State Word) (r : RegionName) (n : Nat) := MemoryAs s r n (fun _ => fp zero32)
private abbrev primitive (rest : Algebra Word) :=
  witnessRest (literalRest (withBf16Sums (withKeyWidth (withLog rest))))

namespace First

private def registerSwaps : List (RegName × RegName) :=
  [("r57_col", "r101_col"),
   ("r57_group", "r101_group"),
   ("r57_lane", "r101_lane"),
   ("r57_left", "r101_left"),
   ("r57_right", "r101_right"),
   ("r57_row", "r101_row"),
   ("r57_value", "r101_value")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vbmm_2", "candidate_vbmm_11"),
   ("candidate_vto_copy_22", "candidate_vto_copy_46"),
   ("candidate_vto_copy_23", "candidate_vto_copy_45")]

private def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private theorem binding :
    ProgramCorrespondence names ((donor.drop 294).take 4) ((candidate.drop 528).take 4) := by
  prove_reduction_correspondence

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : Zeros s "candidate_vto_copy_46" 262144) (right : Zeros s "candidate_vto_copy_45" 262144) :
    ∃ t, Trace (backend rest) limits ((candidate.drop 528).take 4) s t ∧
      Zeros t "candidate_vbmm_11" 131072 := by
  let seed := relabel names.symm s
  let caps := sourceBounds names limits
  have l : Zeros seed "candidate_vto_copy_22" 262144 :=
    source_memory (names := names) (source := "candidate_vto_copy_22") (by decide +kernel) left
  have r : Zeros seed "candidate_vto_copy_23" 262144 :=
    source_memory (names := names) (source := "candidate_vto_copy_23") (by decide +kernel) right
  obtain ⟨t, ran, _, words⟩ := CandidateZeroPlaneDot.execute (primitive rest) caps 32768 16384 seed l r
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl
  have old : Trace (backend rest) caps ((donor.drop 294).take 4) seed t := pin ran widthCandidate55_exact
  exact ⟨relabel names t, binding.transfer_trace (backend rest) limits s t old.ran old.safe,
    target_memory (names := names) (target := "candidate_vbmm_11") (by decide +kernel) words⟩

#axiomsClean execute
end First

namespace Second

private def registerSwaps : List (RegName × RegName) :=
  [("r57_col", "r124_col"),
   ("r57_group", "r124_group"),
   ("r57_lane", "r124_lane"),
   ("r57_left", "r124_left"),
   ("r57_right", "r124_right"),
   ("r57_row", "r124_row"),
   ("r57_value", "r124_value")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vbmm_2", "candidate_vbmm_16"),
   ("candidate_vto_copy_22", "candidate_vto_copy_55"),
   ("candidate_vto_copy_23", "candidate_vto_copy_54")]

private def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private theorem binding :
    ProgramCorrespondence names ((donor.drop 294).take 4) ((candidate.drop 637).take 4) := by
  prove_reduction_correspondence

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : Zeros s "candidate_vto_copy_55" 262144) (right : Zeros s "candidate_vto_copy_54" 262144) :
    ∃ t, Trace (backend rest) limits ((candidate.drop 637).take 4) s t ∧
      Zeros t "candidate_vbmm_16" 131072 := by
  let seed := relabel names.symm s
  let caps := sourceBounds names limits
  have l : Zeros seed "candidate_vto_copy_22" 262144 :=
    source_memory (names := names) (source := "candidate_vto_copy_22") (by decide +kernel) left
  have r : Zeros seed "candidate_vto_copy_23" 262144 :=
    source_memory (names := names) (source := "candidate_vto_copy_23") (by decide +kernel) right
  obtain ⟨t, ran, _, words⟩ := CandidateZeroPlaneDot.execute (primitive rest) caps 32768 16384 seed l r
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl
  have old : Trace (backend rest) caps ((donor.drop 294).take 4) seed t := pin ran widthCandidate55_exact
  exact ⟨relabel names t, binding.transfer_trace (backend rest) limits s t old.ran old.safe,
    target_memory (names := names) (target := "candidate_vbmm_16") (by decide +kernel) words⟩

#axiomsClean execute
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientScoreAdjoint
