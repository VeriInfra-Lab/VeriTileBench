import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorCandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.KeySignedProduct
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint.KeyWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateDeltas
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyAdjoint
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
  | .first => 526
  | .second => 649

def result : Sequence → RegionName
  | .first => "candidate_vbmm_13"
  | .second => "candidate_vbmm_18"

private def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r101_row", "r127_row"),
     ("r101_col", "r127_col"),
     ("r101_lane", "r127_lane"),
     ("r101_group", "r127_group"),
     ("r101_left", "r127_left"),
     ("r101_right", "r127_right"),
     ("r101_value", "r127_value")]
  let storage : List (RegionName × RegionName) :=
    [("candidate_vmul_25", "candidate_vmul_30"),
     ("candidate_vto_copy_36", "candidate_vto_copy_44"),
     ("candidate_vbmm_13", "candidate_vbmm_18")]
  ⟨registers.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    storage.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private theorem secondSource :
    ProgramCorrespondence names (Key.code 128 192).surfaceBody (slice body 649 4) := by
  rw [Key.source]
  prove_reduction_correspondence

private theorem products (s : State Word)
    (left : MemoryAs s "candidate_vmul_25" 131072 (fun _ => fp zero32))
    (right : Head32 s "candidate_vto_copy_36" 196608 Bool.true) :
    KeySignedProduct.Products s := by
  intro i j hi hj
  have read := read32 right hj (rfl : j % 192 = j % 192)
  rw [left i hi, read_fp]
  change IsZero (FP.mul .ieeeValue zero32 ((s.mem "candidate_vto_copy_36" j).read .real).f32)
  by_cases first : j % 192 = 0
  · rw [if_pos first] at read
    rw [read]
    exact ⟨Bool.false, by decide +kernel⟩
  · rw [if_neg first] at read
    exact fp32_product ⟨Bool.false,rfl⟩ read

attribute [local irreducible] relabel local_mla_fa4_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (left : CandidateDeltas.Delta seq s) (right : Head32 s (CandidateGradientCastPass.port seq .query) 196608 Bool.true) :
    ∃ t, Trace (CandidateScores.backend rest) limits (slice body (offset seq) 4) s t ∧
      MemoryAs t (result seq) 196608 (fun _ => fp zero32) := by
  cases seq
  · obtain ⟨t, ran, words⟩ := KeySignedProduct.execute rest limits s (products s left right)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨t, pin ran Key.source, words⟩
  · let seed := relabel names.symm s
    have a : MemoryAs seed "candidate_vmul_25" 131072 (fun _ => fp zero32) :=
      source_memory (names := names) (source := "candidate_vmul_25") (target := "candidate_vmul_30")
        (by decide +kernel) left
    have b : Head32 seed "candidate_vto_copy_36" 196608 Bool.true :=
      at_wide (m := names.symm) (by decide +kernel : names.symm.regions "candidate_vto_copy_44" = "candidate_vto_copy_36") right
    obtain ⟨t, ran, words⟩ := KeySignedProduct.execute rest (sourceBounds names limits) seed
      (products seed a b) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨relabel names t, secondSource.transfer_trace (CandidateScores.backend rest) limits s t ran.ran ran.safe,
      target_memory (names := names) (source := "candidate_vbmm_13") (target := "candidate_vbmm_18")
        (by decide +kernel) words⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.KeyAdjoint
