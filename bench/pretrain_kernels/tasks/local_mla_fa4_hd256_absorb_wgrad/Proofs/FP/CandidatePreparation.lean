import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidatePreparationSource.Inputs
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidatePreparationSource.OutputWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidatePreparationSource.KeyHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferencePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidatePreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf sixteen16 one16 queryWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore (tokens)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidatePreparationSource (names former limits slice donorBody targetBody)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private abbrev SourceInputs := local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix.Inputs
private abbrev configure (rest : Algebra Word) := withBf16Sums (withKeyWidth rest)

structure Ready (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s "candidate_vto_copy" 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "candidate_vto_copy_2" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912
    (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_16" 1835008
    (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)
  gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)

private theorem input_cells (s : State Word) (input : SourceInputs s) :
    SourceInputs (relabel names.symm s) :=
  ⟨source_memory (names := names) (source := "parameter0") (by decide +kernel) input.wq,
    source_memory (names := names) (source := "parameter1") (by decide +kernel) input.gq,
    source_memory (names := names) (source := "parameter2") (by decide +kernel) input.projQ,
    source_memory (names := names) (source := "parameter3") (by decide +kernel) input.wk,
    source_memory (names := names) (source := "parameter4") (by decide +kernel) input.gk,
    source_memory (names := names) (source := "parameter5") (by decide +kernel) input.projK,
    source_memory (names := names) (source := "parameter6") (by decide +kernel) input.wo,
    source_memory (names := names) (source := "input0") (by decide +kernel) input.tokens⟩

private theorem undo_rename (ren : Renaming) (s : State Word) : relabel ren.symm (relabel ren s) = s := by
  have involution : ren.symm.symm = ren := by cases ren; simp only [Renaming.symm, Equiv.symm_symm]
  have using_inverse := relabel_inverse ren.symm s
  rwa [involution] at using_inverse

private theorem unrename_initial (ren : Renaming) {M : Algebra Word} {bounds : RegionName → Nat}
    {code : List ComputeStmt} {s t : State Word} (ran : Trace M bounds code s t) :
    Trace M bounds code (relabel ren.symm (relabel ren s)) t :=
  (undo_rename ren s).symm ▸ ran

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {value : Nat → Cell Word}
    (ran : Trace M former code s t) (untouched : code.all (avoids r) = Bool.true)
    (initial : MemoryAs s r n value) : MemoryAs t r n value :=
  fun i live => (preserved M r i code untouched s t ran.ran).trans (initial i live)

private theorem partition :
    slice targetBody 0 70 ++ (slice targetBody 70 5 ++ slice targetBody 75 5) = targetBody.take 80 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : SourceInputs s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (arithmetic rest) limits (targetBody.take 80) s t ∧ Ready t := by
  let M := arithmetic rest
  obtain ⟨a, first, ready⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix.execute
    (literalRest (configure rest)) (relabel names.symm s) (input_cells s input)
  obtain ⟨b, outputRun, output⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePreparation.output
    (configure rest) a ready.outputWeightScaled
  obtain ⟨t, keyRun, keys⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePreparation.keys
    (configure rest) b (keep outputRun (by decide +kernel) ready.keyHeadsScaled)
  have p0 := CandidatePreparationSource.Inputs.transport M s a first
  have p1 := CandidatePreparationSource.OutputWeights.transport M (relabel names a) b
    (unrename_initial names outputRun)
  have p2 := CandidatePreparationSource.KeyHeads.transport M (relabel names b) t (unrename_initial names keyRun)
  have ran := pin (p0.concat (p1.concat p2)) partition
  have tail := outputRun.concat keyRun
  exact ⟨relabel names t, ran,
    ⟨target_memory (names := names) (target := "input0") (by decide +kernel) (keep tail (by decide +kernel) ready.tokens),
      target_memory (names := names) (target := "candidate_vto_copy") (by decide +kernel)
        (keep tail (by decide +kernel) ready.queryWeight),
      target_memory (names := names) (target := "candidate_vto_copy_1") (by decide +kernel)
        (keep tail (by decide +kernel) ready.queryGain),
      target_memory (names := names) (target := "candidate_vto_copy_2") (by decide +kernel)
        (keep tail (by decide +kernel) ready.queryHeads),
      target_memory (names := names) (target := "candidate_vto_copy_3") (by decide +kernel)
        (keep tail (by decide +kernel) ready.keyWeight),
      target_memory (names := names) (target := "candidate_vto_copy_4") (by decide +kernel)
        (keep tail (by decide +kernel) ready.keyGain),
      target_memory (names := names) (source := "vto_copy_18") (target := "candidate_vto_copy_16")
        (by decide +kernel) keys,
      target_memory (names := names) (target := "candidate_vto_copy_6") (by decide +kernel)
        (keep keyRun (by decide +kernel) output),
      fun i live => (preserved M "input1" i _ (by decide +kernel) s _ ran.ran).trans (gradient i live)⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidatePreparation
