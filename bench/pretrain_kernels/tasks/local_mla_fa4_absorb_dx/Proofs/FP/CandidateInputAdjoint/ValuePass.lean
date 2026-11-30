import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.ValueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateDeltas
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateInputAdjoint.ValuePass

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp causalOff)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateScoreSource (body limits slice)
open local_mla_fa4_absorb_dx.CandidateInputAdjoint

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 6000000

def offset : Sequence → Nat
  | .first => 540
  | .second => 663

def result : Sequence → RegionName
  | .first => "candidate_vbmm_14"
  | .second => "candidate_vbmm_19"

private def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r104_row", "r130_row"),
     ("r104_col", "r130_col"),
     ("r104_lane", "r130_lane"),
     ("r104_group", "r130_group"),
     ("r104_left", "r130_left"),
     ("r104_right", "r130_right"),
     ("r104_value", "r130_value")]
  let storage : List (RegionName × RegionName) :=
    [("candidate_vexp", "candidate_vexp_1"),
     ("candidate_vto_copy_39", "candidate_vto_copy_47"),
     ("candidate_vbmm_14", "candidate_vbmm_19")]
  ⟨registers.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    storage.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private theorem secondSource :
    ProgramCorrespondence names (Value.code 128 128).surfaceBody (slice body 663 4) := by
  rw [Value.source]
  prove_reduction_correspondence

private theorem products (s : State Word)
    (left : MemoryAs s "candidate_vexp" 131072 (fun i => fp (CandidateGradientNormalizeWords.probability i)))
    (right : MemoryAs s "candidate_vto_copy_39" 131072 (fun _ => fp zero32)) :
    ValueWords.Products s := by
  intro i j hi hj
  rw [left i hi, right j hj]
  simp only [read_fp]
  unfold CandidateGradientNormalizeWords.probability
  cases causalOff i <;> decide +kernel

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (left : CandidateDeltas.Rebuilt seq s) (right : CandidateGradientCastPass.WideZeros s seq .upstream) :
    ∃ t, Trace (CandidateScores.backend rest) limits (slice body (offset seq) 4) s t ∧
      MemoryAs t (result seq) 131072 (fun _ => fp zero32) := by
  cases seq
  · obtain ⟨t, ran, words⟩ := ValueWords.execute rest limits s (products s left right)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨t, pin ran Value.source, words⟩
  · let seed := relabel names.symm s
    have a : MemoryAs seed "candidate_vexp" 131072 (fun i => fp (CandidateGradientNormalizeWords.probability i)) :=
      source_memory (names := names) (source := "candidate_vexp") (target := "candidate_vexp_1")
        (by decide +kernel) left
    have b : MemoryAs seed "candidate_vto_copy_39" 131072 (fun _ => fp zero32) :=
      source_memory (names := names) (source := "candidate_vto_copy_39") (target := "candidate_vto_copy_47")
        (by decide +kernel) right
    obtain ⟨t, ran, words⟩ := ValueWords.execute rest (sourceBounds names limits) seed
      (products seed a b) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨relabel names t, secondSource.transfer_trace (CandidateScores.backend rest) limits s t ran.ran ran.safe,
      target_memory (names := names) (source := "candidate_vbmm_14") (target := "candidate_vbmm_19")
        (by decide +kernel) words⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateInputAdjoint.ValuePass
