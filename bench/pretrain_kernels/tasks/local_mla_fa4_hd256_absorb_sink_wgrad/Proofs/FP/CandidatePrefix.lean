import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferencePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidatePrefixSource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefix

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf sixteen16 one16 queryWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore (tokens)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000

private abbrev reference := Kernels.original.surfaceBody
private abbrev target := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

open CandidatePrefixSource (names transport)

private theorem stage_layout :
    slice reference 70 5 ++ slice reference 75 10 = slice reference 70 15 := rfl

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem prepare_input {s : State Word} (input : ReferencePrefix.Inputs s) :
    ReferencePrefix.Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) (source := "parameter0") (by decide +kernel) input.wq,
    source_memory (names := names) (source := "parameter1") (by decide +kernel) input.gq,
    source_memory (names := names) (source := "parameter2") (by decide +kernel) input.projQ,
    source_memory (names := names) (source := "parameter3") (by decide +kernel) input.wk,
    source_memory (names := names) (source := "parameter4") (by decide +kernel) input.gk,
    source_memory (names := names) (source := "parameter5") (by decide +kernel) input.projK,
    source_memory (names := names) (source := "parameter6") (by decide +kernel) input.wo,
    source_memory (names := names) (source := "input0") (by decide +kernel) input.tokens⟩

structure Prepared (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "candidate_vto_copy_2" 524288 (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_18" 1835008 (fun i =>
    bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)
  sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16)


private structure ReferenceWords (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s "vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "vto_copy_2" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "vto_copy_3" 294912
    (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "vto_copy_4" 512 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "vto_copy_18" 1835008 (fun i =>
    bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)
  sink : MemoryAs s "vto_copy_14" 8 (fun _ => bf negativeInf16)

attribute [local irreducible] Kernels.original in
private theorem reference_parts (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (raw : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ a t, Trace (model rest) limits (reference.take 85) s a ∧
      Trace (model rest) limits (slice reference 94 5) a t ∧ ReferenceWords t := by
  obtain ⟨a, first, data⟩ := ReferencePrefix.execute (literalRest rest) s input
  have firstRun : Trace (model rest) limits (reference.take 70) s a := first
  obtain ⟨b, castRun, output⟩ := ReferencePreparation.output rest a data.outputWeightScaled
  obtain ⟨c, sinkRun, sink⟩ := ReferenceSink.narrow_sink rest b
    (keep (firstRun.concat castRun) (by decide +kernel)
      raw)
  obtain ⟨t, keysRun, heads⟩ := ReferencePreparation.keys rest c
    (keep (castRun.concat sinkRun) (by decide +kernel) data.keyHeadsScaled)
  have middle : Trace (model rest) limits (slice reference 70 15) a c := stage_layout ▸ castRun.concat sinkRun
  have firstEightyFive := local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames.concatenate_prefix (body := reference) firstRun middle
  have retained := middle.concat keysRun
  exact ⟨c, t, firstEightyFive, keysRun,
    ⟨keep retained (by decide +kernel) data.tokens, keep retained (by decide +kernel) data.queryWeight,
      keep retained (by decide +kernel) data.queryGain, keep retained (by decide +kernel) data.queryHeads,
      keep retained (by decide +kernel) data.keyWeight, keep retained (by decide +kernel) data.keyGain,
      heads, keep (sinkRun.concat keysRun) (by decide +kernel) output, keep keysRun (by decide +kernel) sink⟩⟩

attribute [local irreducible] relabel Kernels.original Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (raw : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (model rest) limits (target.take 90) s t ∧ Prepared t := by
  let seed := relabel names.symm s
  obtain ⟨a, t, first, last, words⟩ := reference_parts rest seed (prepare_input input)
    (source_memory (names := names) (source := "parameter7") (by decide +kernel) raw)
  exact ⟨relabel names t, transport (model rest) s a t first last,
    ⟨target_memory (names := names) (target := "input0") (by decide +kernel) words.tokens,
      target_memory (names := names) (target := "candidate_vto_copy") (by decide +kernel) words.queryWeight,
      target_memory (names := names) (target := "candidate_vto_copy_1") (by decide +kernel) words.queryGain,
      target_memory (names := names) (target := "candidate_vto_copy_2") (by decide +kernel) words.queryHeads,
      target_memory (names := names) (target := "candidate_vto_copy_3") (by decide +kernel) words.keyWeight,
      target_memory (names := names) (target := "candidate_vto_copy_4") (by decide +kernel) words.keyGain,
      target_memory (names := names) (target := "candidate_vto_copy_18") (by decide +kernel) words.keyHeads,
      target_memory (names := names) (target := "candidate_vto_copy_6") (by decide +kernel) words.outputWeight,
      target_memory (names := names) (target := "candidate_vto_copy_14") (by decide +kernel) words.sink⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefix
