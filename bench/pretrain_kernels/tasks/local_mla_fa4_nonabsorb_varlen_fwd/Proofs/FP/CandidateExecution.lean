import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.KeyProduct
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.ValueProduct
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.HeadPack
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.Score
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.Weights
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.Values
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.Later
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSource.Output
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateStem
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateSuffix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateHeadProducts

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadData (FirstHeads)
open local_mla_fa4_absorb_varlen_fwd.QueryHeadWords (HeadZeros)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateSource (slice donorBody targetBody former limits names join transfer)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 18000000

private theorem keep_heads {A : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (run : Trace A limits code s t) (frame : code.all (avoids "candidate_vcat_4") = Bool.true)
    (known : HeadZeros s "candidate_vcat_4" 8192 64) : HeadZeros t "candidate_vcat_4" 8192 64 := by
  intro h lane
  obtain ⟨sign, word⟩ := known h lane
  exact ⟨sign, (preserved A "candidate_vcat_4" _ _ frame _ _ run.ran).trans word⟩

private theorem keep_key {A : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (run : Trace A limits code s t) (frame : code.all (avoids "candidate_vcat_5") = Bool.true)
    (known : ZeroMemory s "candidate_vcat_5" 64) : ZeroMemory t "candidate_vcat_5" 64 := by
  intro i live
  obtain ⟨sign, word⟩ := known i live
  exact ⟨sign, (preserved A "candidate_vcat_5" i _ frame _ _ run.ran).trans word⟩

private theorem head_source {s : State Word} {old new : RegionName} {side : Bool}
    (binding : names.regions old = new) (word : FirstHeads s new side) :
    FirstHeads (relabel names.symm s) old side := by
  constructor
  · intro h
    change s.mem (names.regions old) _ = _
    rw [binding]
    exact word.first h
  · intro h lane later
    change ∃ sign : Bool, s.mem (names.regions old) _ = bf (FP.Value.zero .bf16 sign)
    rw [binding]
    exact word.later h lane later

private theorem donorBody_layout :
    slice donorBody 329 10 ++ (slice donorBody 339 4 ++ (slice donorBody 343 38 ++ (slice donorBody 381 4 ++ (slice donorBody 385 112 ++ (slice donorBody 497 17))))) =
      donorBody.drop 329 := rfl

private theorem targetBody_layout :
    slice targetBody 338 10 ++ (slice targetBody 348 4 ++ (slice targetBody 352 38 ++ (slice targetBody 390 4 ++ (slice targetBody 394 112 ++ (slice targetBody 506 17))))) =
      targetBody.drop 338 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let A := backend rest
  let M := primitive rest
  obtain ⟨a, prepared, inputs⟩ := CandidateStem.execute rest s input
  obtain ⟨b, rotated, qZero, kZero⟩ := CandidateRotation.execute rest a inputs.query
    (fun i live => inputs.rawKey i (by omega)) inputs.cosine inputs.sine
  have normalized := keep rotated (by decide +kernel) inputs.normalized
  have weights := keep rotated (by decide +kernel) inputs.headWeights
  obtain ⟨k, keys, keyWords⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadProducts.Keys.execute M Bool.false
    (relabel names.symm b) (source_memory (names := names) rfl normalized)
    (source_memory (names := names) rfl weights)
  obtain ⟨v, values, valueWords⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateHeadProducts.Values.execute M Bool.false k
    (keep keys (by decide +kernel) (source_memory (names := names) rfl normalized))
    (keep keys (by decide +kernel) (source_memory (names := names) rfl weights))
  let c := relabel names k
  let d := relabel names v
  have keyRun := CandidateSource.KeyProduct.transport A b k keys
  have valueRun := CandidateSource.ValueProduct.transport A c v
    ((relabel_inverse names.symm k).symm ▸ values)
  have products := keyRun.concat valueRun
  have q : MemoryAs d "candidate_vmm_1" 1536
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))) :=
    fun i live => keep (rotated.concat products) (by decide +kernel) inputs.query i (by omega)
  have kts := target_memory (names := names) (by decide +kernel : names.regions "candidate_vbmm_2" = "candidate_vbmm")
    (keep values (by decide +kernel) keyWords)
  have kFirst : MemoryAs d "candidate_vbmm" 1024
      (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))) := by
    intro i live
    simpa only [Nat.mod_eq_of_lt live] using kts i (by omega)
  obtain ⟨e, joined, queryHeads, keyHeads⟩ := CandidateConcat.execute M d q kFirst
    (keep_heads products (by decide +kernel) qZero) (keep_key products (by decide +kernel) kZero)
  have vals := target_memory (names := names) (by decide +kernel : names.regions "candidate_vbmm_3" = "candidate_vbmm_1") valueWords
  have outWeight := keep (rotated.concat (products.concat joined)) (by decide +kernel) inputs.outputWeights
  obtain ⟨t, suffix, word⟩ := CandidateSuffix.execute rest (relabel names.symm e)
    (head_source rfl queryHeads) (head_source rfl keyHeads)
    (source_memory (names := names) rfl (keep joined (by decide +kernel) vals))
    (source_memory (names := names) rfl outWeight)
  have program : ProgramCorrespondence names (donorBody.drop 329) (targetBody.drop 338) := by
    rw [← donorBody_layout, ← targetBody_layout]
    exact join CandidateSource.HeadPack.correspondence (join CandidateSource.Score.correspondence (join CandidateSource.Weights.correspondence (join CandidateSource.Values.correspondence (join CandidateSource.Later.correspondence (CandidateSource.Output.correspondence)))))
  have limitsChecked : Transfers A former (sourceBounds names limits) (donorBody.drop 329) := by
    rw [← donorBody_layout]
    exact append (CandidateSource.HeadPack.bounded A) (append (CandidateSource.Score.bounded A) (append (CandidateSource.Weights.bounded A) (append (CandidateSource.Values.bounded A) (append (CandidateSource.Later.bounded A) ((CandidateSource.Output.bounded A))))))
  have at320 := concatenate_prefix (body := targetBody) (offset := 250) (count := 70) prepared rotated
  have at324 := concatenate_prefix (body := targetBody) (offset := 320) (count := 4) at320 keyRun
  have at328 := concatenate_prefix (body := targetBody) (offset := 324) (count := 4) at324 valueRun
  have at338 := concatenate_prefix (body := targetBody) (offset := 328) (count := 10) at328 joined
  exact ⟨relabel names t, concatenate_tail (body := targetBody) (offset := 338) at338
    (transfer A _ _ e t program limitsChecked suffix), (relabel_mem names t "out" 0).trans word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.CandidateExecution
