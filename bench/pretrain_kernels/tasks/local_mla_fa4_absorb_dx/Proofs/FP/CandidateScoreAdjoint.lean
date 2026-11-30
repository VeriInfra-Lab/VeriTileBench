import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScoreAdjointTileWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientCastPass
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateScoreAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateScoreSource (body limits slice)
open CandidateGradientCastPass (WideZeros)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

def offset : Sequence → Nat
  | .first => 498
  | .second => 621

def result : Sequence → RegionName
  | .first => "candidate_vbmm_11"
  | .second => "candidate_vbmm_16"

private def secondNames : Renaming :=
  let regs : List (RegName × RegName) :=
    [("r95_row", "r121_row"), ("r95_col", "r121_col"), ("r95_lane", "r121_lane"),
     ("r95_group", "r121_group"), ("r95_left", "r121_left"), ("r95_right", "r121_right"),
     ("r95_value", "r121_value")]
  let ports : List (RegionName × RegionName) :=
    [("candidate_vto_copy_39", "candidate_vto_copy_47"), ("candidate_vto_copy_38", "candidate_vto_copy_46"),
     ("candidate_vbmm_11", "candidate_vbmm_16")]
  ⟨regs.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    ports.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private theorem secondSource :
    ProgramCorrespondence secondNames (CandidateScoreAdjointTile.code 128 128).surfaceBody (slice body 621 4) := by
  rw [CandidateScoreAdjointTile.source]
  prove_reduction_correspondence

private theorem products (s : State Word)
    (left : MemoryAs s "candidate_vto_copy_39" 131072 (fun _ => fp zero32))
    (right : MemoryAs s "candidate_vto_copy_38" 131072 (fun _ => fp zero32)) :
    CandidateScoreAdjointTileWords.Products s := by
  intro a b ha hb
  rw [left a ha, right b hb]
  simp only [read_fp]
  decide +kernel

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (left : WideZeros s seq .upstream) (right : WideZeros s seq .value) :
    ∃ t, Trace (CandidateScores.backend rest) limits (slice body (offset seq) 4) s t ∧
      MemoryAs t (result seq) 131072 (fun _ => fp zero32) := by
  cases seq
  · obtain ⟨t, ran, words⟩ := CandidateScoreAdjointTileWords.execute rest limits s
      (products s left right) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨t, pin ran CandidateScoreAdjointTile.source, words⟩
  · let seed := relabel secondNames.symm s
    have l : MemoryAs seed "candidate_vto_copy_39" 131072 (fun _ => fp zero32) :=
      source_memory (names := secondNames) (source := "candidate_vto_copy_39") (target := "candidate_vto_copy_47")
        (by decide +kernel) left
    have r : MemoryAs seed "candidate_vto_copy_38" 131072 (fun _ => fp zero32) :=
      source_memory (names := secondNames) (source := "candidate_vto_copy_38") (target := "candidate_vto_copy_46")
        (by decide +kernel) right
    obtain ⟨t, ran, words⟩ := CandidateScoreAdjointTileWords.execute rest (sourceBounds secondNames limits)
      seed (products seed l r) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨relabel secondNames t, secondSource.transfer_trace (CandidateScores.backend rest) limits s t ran.ran ran.safe,
      target_memory (names := secondNames) (source := "candidate_vbmm_11") (by decide +kernel) words⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateScoreAdjoint
