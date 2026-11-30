import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkPreparationTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateInitial

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest candidate_trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000

private abbrev limits := WitnessInput.bounds
private abbrev code := Kernels.candidate.surfaceBody
private abbrev target := (code.drop 80).take 10
private abbrev donor :=
  (local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody.drop 80).take 10

private def names : Renaming :=
  ⟨Equiv.refl _, Equiv.swap "candidate_vto_copy_14" "candidate_vto_copy_18"⟩

private theorem binding : ProgramCorrespondence names donor target := by
  prove_register_correspondence

attribute [local irreducible] relabel Kernels.candidate in
private theorem sink (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (model rest) limits target s t ∧
      MemoryAs t "candidate_vto_copy_18" 8 (fun _ => bf (FP.Value.infinity .bf16 Bool.true)) := by
  let reserved := sourceBounds names limits
  let seed := relabel names.symm s
  have value : MemoryAs seed "parameter7" 8 (fun _ => fp negativeInfinity) :=
    source_memory (names := names) (source := "parameter7") (by decide +kernel) input
  obtain ⟨t, ran, word, _⟩ := candidate_trace rest reserved seed
    (by decide +kernel) (by decide +kernel) (by decide +kernel) value
  exact ⟨relabel names t, binding.transfer_trace (model rest) limits s t ran.ran ran.safe,
    target_memory (names := names) (target := "candidate_vto_copy_18") (by decide +kernel) word⟩

private theorem keep {M : Algebra Word} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits target s t) (frame : target.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem sink_frame : (code.take 80).all (avoids "parameter7") = Bool.true := by decide +kernel

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (raw : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (model rest) limits (code.take 90) s t ∧ CandidatePrefix.Prepared t ∧
      MemoryAs t "candidate_vto_copy_18" 8 (fun _ => bf (FP.Value.infinity .bf16 Bool.true)) := by
  obtain ⟨a, first, p⟩ := CandidatePrefix.execute (literalRest rest) s input
  have value : MemoryAs a "parameter7" 8 (fun _ => fp negativeInfinity) := fun i live =>
    (preserved (model rest) "parameter7" i _ sink_frame s a first.ran).trans (raw i live)
  obtain ⟨t, restRun, saved⟩ := sink rest a value
  exact ⟨t, concatenate_prefix (body := code) first restRun,
    ⟨keep restRun (by decide +kernel) p.tokens, keep restRun (by decide +kernel) p.queryWeight,
      keep restRun (by decide +kernel) p.queryGain, keep restRun (by decide +kernel) p.queryHeads,
      keep restRun (by decide +kernel) p.keyWeight, keep restRun (by decide +kernel) p.keyGain,
      keep restRun (by decide +kernel) p.keyHeads, keep restRun (by decide +kernel) p.outputWeight⟩, saved⟩

#axiomsClean sink
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateInitial
