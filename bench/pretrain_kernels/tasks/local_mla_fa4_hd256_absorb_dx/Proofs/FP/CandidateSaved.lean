import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateQuerySaved
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateKeySaved

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateSaved

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 sixteen16 sixteen32 inverse16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open CandidateFrontSource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 9500000

structure Saved (s : State Word) : Prop where
  queryInput : MemoryAs s "candidate_vto_copy_16" 65536 (fun _ => fp sixteen32)
  queryNorm : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)
  keyInput : MemoryAs s "candidate_vto_copy_18" 131072 (fun _ => fp sixteen32)
  keyNorm : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)
  queryWeight : MemoryAs s "candidate_vto_copy" 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryHeads : MemoryAs s "candidate_vto_copy_2" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912
    (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))

private theorem split_source (body : List ComputeStmt) (offset first second : Nat) :
    slice body offset first ++ slice body (offset + first) second =
      slice body offset (first + second) := by
  simpa only [slice, List.drop_drop, Nat.add_comm offset first] using
    (List.take_add (l := body.drop offset) (i := first) (j := second)).symm

private theorem tail_of_trace {M : Algebra Word} {before after : List ComputeStmt} {s a t : State Word}
    (front : Trace M limits before s a) (whole : Trace M limits (before ++ after) s t) :
    Trace M limits after a t := by
  obtain ⟨ran, safe⟩ := whole
  rw [run_append, front.ran, Option.bind_some] at ran
  exact ⟨ran, ((Safety.traceSafeList_append M limits before after s).mp safe).2 a front.ran⟩

private theorem cut {M : Algebra Word} {before after : List ComputeStmt} {s t : State Word}
    (whole : Trace M limits (before ++ after) s t) :
    ∃ a, Trace M limits before s a ∧ Trace M limits after a t := by
  have ran := whole.ran
  rw [run_append] at ran
  cases found : run M before s with
  | none => simp [found] at ran
  | some a =>
    have ps := (Safety.traceSafeList_append M limits before after s).mp whole.safe
    have first : Trace M limits before s a := ⟨found, ps.1⟩
    exact ⟨a, first, tail_of_trace first whole⟩

private theorem retained {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {v : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (before : MemoryAs s r n v) : MemoryAs t r n v :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (before i hi)

attribute [local irreducible] Kernels.candidate in
theorem execute_prepared (rest : Algebra Word) (a : State Word) (p : CandidatePreparation.Ready a) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 80 176) a t ∧
      CandidateRotary.Ready t ∧ Saved t := by
  obtain ⟨t, rotated, z⟩ := CandidateRotary.execute_prepared rest a p
  obtain ⟨q, query, qInput, qNorm⟩ := CandidateQuerySaved.execute rest a p
  have afterQuery : Trace (arithmetic rest) limits (slice targetBody 114 142) q t :=
    tail_of_trace query ((split_source targetBody 80 34 142).symm ▸ rotated)
  have toKey : Trace (arithmetic rest) limits
      (slice targetBody 114 31 ++ slice targetBody 145 111) q t :=
    (split_source targetBody 114 31 111).symm ▸ afterQuery
  obtain ⟨k, _, afterProjection⟩ := cut toKey
  have latent : MemoryAs k "candidate_vmm_2" 147456
      (fun i => bf (VeriTile.Triton.FP.NonAbsorbWideScore.initialLatent (decide (i % 576 < 512)))) :=
    fun i hi => (preserved (arithmetic rest) "candidate_vmm_2" i _ (by decide +kernel)
      k t afterProjection.ran).symm.trans (z.latent i hi)
  obtain ⟨endKey, key, kInput, kNorm⟩ := CandidateKeySaved.execute rest k latent
  have afterKey : Trace (arithmetic rest) limits (slice targetBody 171 85) endKey t :=
    tail_of_trace key ((split_source targetBody 145 26 85).symm ▸ afterProjection)
  exact ⟨t, rotated, z,
    ⟨retained afterQuery (by decide +kernel) qInput,
      retained afterQuery (by decide +kernel) qNorm,
      retained afterKey (by decide +kernel) kInput,
      retained afterKey (by decide +kernel) kNorm,
      retained rotated (by decide +kernel) p.queryGain,
      retained rotated (by decide +kernel) p.keyGain,
      retained rotated (by decide +kernel) p.queryWeight,
      retained rotated (by decide +kernel) p.queryHeads,
      retained rotated (by decide +kernel) p.keyWeight⟩⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (arithmetic rest) limits (targetBody.take 256) s t ∧
      CandidateRotary.Ready t ∧ Saved t := by
  obtain ⟨a, prepared, p⟩ := CandidatePreparation.execute rest s input gradient
  obtain ⟨t, rotated, z, saved⟩ := execute_prepared rest a p
  exact ⟨t, concatenate_prefix (limits := limits) (body := targetBody)
    (offset := 80) (count := 176) prepared rotated, z, saved⟩

#axiomsClean execute_prepared
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateSaved
