import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorCandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.QuerySignedProduct
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.QueryWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateDeltas
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.QueryAdjoint
open local_mla_fa4_absorb_dx

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (zero_mul_head)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_dx.CandidateScoreSource (body limits slice)
open local_mla_fa4_absorb_dx.CandidateInputAdjoint

open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head32 read32)
open local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateScores (at_wide)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero fp32_product)
noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 6000000

def offset : Sequence → Nat
  | .first => 512
  | .second => 635

def result : Sequence → RegionName
  | .first => "candidate_vbmm_12"
  | .second => "candidate_vbmm_17"

private def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r98_row", "r124_row"),
     ("r98_col", "r124_col"),
     ("r98_lane", "r124_lane"),
     ("r98_group", "r124_group"),
     ("r98_left", "r124_left"),
     ("r98_right", "r124_right"),
     ("r98_value", "r124_value")]
  let storage : List (RegionName × RegionName) :=
    [("candidate_vmul_25", "candidate_vmul_30"),
     ("candidate_vto_copy_37", "candidate_vto_copy_45"),
     ("candidate_vbmm_12", "candidate_vbmm_17")]
  ⟨registers.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    storage.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private theorem secondSource :
    ProgramCorrespondence names (Query.code 128 192).surfaceBody (slice body 635 4) := by
  rw [Query.source]
  prove_reduction_correspondence

private theorem products (s : State Word)
    (left : MemoryAs s "candidate_vmul_25" 131072 (fun _ => fp zero32))
    (right : Head32 s "candidate_vto_copy_37" 196608 Bool.false) :
    QuerySignedProduct.Products s := by
  intro i j hi hj
  exact local_mla_fa4_te_rope_nonabsorb_dx.SignedQueryDot.term left right hi hj

attribute [local irreducible] relabel local_mla_fa4_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (left : CandidateDeltas.Delta seq s) (right : Head32 s (CandidateGradientCastPass.port seq .key) 196608 Bool.false) :
    ∃ t, Trace (CandidateScores.backend rest) limits (slice body (offset seq) 4) s t ∧
      MemoryAs t (result seq) 196608 (fun _ => fp zero32) := by
  cases seq
  · obtain ⟨t, ran, words⟩ := QuerySignedProduct.execute rest limits s (products s left right)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨t, pin ran Query.source, words⟩
  · let seed := relabel names.symm s
    have a : MemoryAs seed "candidate_vmul_25" 131072 (fun _ => fp zero32) :=
      source_memory (names := names) (source := "candidate_vmul_25") (target := "candidate_vmul_30")
        (by decide +kernel) left
    have b : Head32 seed "candidate_vto_copy_37" 196608 Bool.false :=
      at_wide (m := names.symm) (by decide +kernel : names.symm.regions "candidate_vto_copy_45" = "candidate_vto_copy_37") right
    obtain ⟨t, ran, words⟩ := QuerySignedProduct.execute rest (sourceBounds names limits) seed
      (products seed a b) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨relabel names t, secondSource.transfer_trace (CandidateScores.backend rest) limits s t ran.ran ran.safe,
      target_memory (names := names) (source := "candidate_vbmm_12") (target := "candidate_vbmm_17")
        (by decide +kernel) words⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.QueryAdjoint
