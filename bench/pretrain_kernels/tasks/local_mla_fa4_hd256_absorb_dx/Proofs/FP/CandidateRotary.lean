import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateRotaryDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateFrontSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateFrontSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateFrontSource.RotaryQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateFrontSource.RotaryKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRotary

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent keyWeight)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open CandidateFrontSource

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 6100000
attribute [local irreducible] Transfers

private abbrev oldNames := local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource.names

private theorem layout (code : List ComputeStmt) :
    slice code 80 57 ++ (slice code 137 49 ++ (slice code 186 35 ++ slice code 221 35)) =
      slice code 80 176 := by
  unfold slice
  rw [← List.drop_drop (i := 35) (j := 186), ← List.take_add]
  rw [← List.drop_drop (i := 49) (j := 137), ← List.take_add]
  rw [← List.drop_drop (i := 57) (j := 80), ← List.take_add]

private theorem binding :
    ProgramCorrespondence names (slice donorBody 80 176) (slice targetBody 80 176) :=
  layout donorBody ▸ layout targetBody ▸
    join Query.correspondence (join Key.correspondence (join RotaryQuery.correspondence RotaryKey.correspondence))

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 80 176) :=
  layout donorBody ▸
    append (Query.bounded M) (append (Key.bounded M) (append (RotaryQuery.bounded M) (RotaryKey.bounded M)))

private abbrev grad (s : State Word) := MemoryAs s "input1" 131072 (fun _ => bf plus16)

structure Ready (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))
  latent : MemoryAs s "candidate_vmm_2" 147456
    (fun i => bf (initialLatent (decide (i % 576 < 512))))
  coefficients : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent)
  queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1835008
    (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)
  gradient : grad s

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName} {n : Nat}
    {v : Nat → Cell Word} (ran : Trace M limits (slice targetBody 80 176) s t)
    (frame : (slice targetBody 80 176).all (avoids r) = Bool.true)
    (before : MemoryAs s r n v) : MemoryAs t r n v :=
  fun i inside => (preserved M r i _ frame s t ran.ran).trans (before i inside)

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_prepared (rest : Algebra Word) (a : State Word) (p : CandidatePreparation.Ready a) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 80 176) a t ∧ Ready t := by
  let before := relabel names.symm a
  let seed := relabel oldNames.symm before
  have donorInput : CandidateRotaryDonor.Inputs seed :=
    ⟨source_memory (names := oldNames) (source := "input0") (by decide +kernel)
        (source_memory (names := names) (source := "input0") (by decide +kernel) p.tokens),
      source_memory (names := oldNames) (source := "candidate_vto_copy") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vto_copy") (by decide +kernel) p.queryWeight),
      source_memory (names := oldNames) (source := "candidate_vto_copy_1") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vto_copy_1") (by decide +kernel) p.queryGain),
      source_memory (names := oldNames) (source := "candidate_vto_copy_2") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vto_copy_2") (by decide +kernel) p.queryHeads),
      source_memory (names := oldNames) (source := "candidate_vto_copy_3") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vto_copy_3") (by decide +kernel) p.keyWeight),
      source_memory (names := oldNames) (source := "candidate_vto_copy_4") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vto_copy_4") (by decide +kernel) p.keyGain)⟩
  obtain ⟨t, ran, q, latent, coeff, qr, kr⟩ := CandidateRotaryDonor.execute rest seed donorInput
  let middle := relabel oldNames t
  have prior := local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource.transport_rotary (arithmetic rest) before t ran
  have attached := transfer (arithmetic rest) _ _ a middle binding (bounded (arithmetic rest)) prior
  exact ⟨relabel names middle, attached,
    ⟨target_memory (names := names) (source := "candidate_vmm_1") (by decide +kernel)
        (target_memory (names := oldNames) (target := "candidate_vmm_1") (by decide +kernel) q),
      target_memory (names := names) (source := "candidate_vmm_2") (by decide +kernel)
        (target_memory (names := oldNames) (target := "candidate_vmm_2") (by decide +kernel) latent),
      target_memory (names := names) (source := "candidate_vto_copy_20") (by decide +kernel)
        (target_memory (names := oldNames) (target := "candidate_vto_copy_20") (by decide +kernel) coeff),
      target_memory (names := names) (source := "candidate_vcat") (by decide +kernel)
        (target_memory (names := oldNames) (target := "candidate_vcat") (by decide +kernel) qr),
      target_memory (names := names) (source := "candidate_vcat_1") (by decide +kernel)
        (target_memory (names := oldNames) (target := "candidate_vcat_1") (by decide +kernel) kr),
      keep attached (by decide +kernel) p.keyHeads,
      keep attached (by decide +kernel) p.outputWeight,
      keep attached (by decide +kernel) p.gradient⟩⟩

theorem execute (rest : Algebra Word) (s : State Word)
    (input : local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix.Inputs s) (gradient : grad s) :
    ∃ t, Trace (arithmetic rest) limits (targetBody.take 256) s t ∧ Ready t := by
  obtain ⟨a, prepared, p⟩ := CandidatePreparation.execute rest s input gradient
  obtain ⟨t, rotated, ready⟩ := execute_prepared rest a p
  exact ⟨t, concatenate_prefix (limits := limits) (body := targetBody) (offset := 80)
    (count := 176) prepared rotated, ready⟩

#axiomsClean execute_prepared
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRotary
