import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateValueWeights

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValuePaths

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
  (runCandidate62 safeCandidate62 widthCandidate62 widthCandidate62_exact
   runCandidate73 safeCandidate73 widthCandidate73 widthCandidate73_exact)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateSource
  (firstNarrowNames firstNarrow secondNarrowNames secondNarrow)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

private abbrev limits := ReferenceTransport.bounds
private abbrev surface := Kernels.candidate.surfaceBody
private abbrev packedWord :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateValueWeights.word

private abbrev latent (s : State Word) :=
  MemoryAs s "candidate_vto_copy_22" 131072
    (fun _ => bf VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)

attribute [local irreducible] Kernels.candidate runCandidate62 relabel in
private theorem narrow_first (rest : Algebra Word) (s : State Word)
    (probs : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell) :
    ∃ t, Trace (model rest) limits ((surface.drop 350).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_28" 131072 (fun i => bf (packedWord i)) := by
  let names := firstNarrowNames
  let seed := relabel names.symm s
  let t := runCandidate62 rest 131072 seed
  have ran : Trace (model rest) (sourceBounds names limits) (widthCandidate62 131072).surfaceBody seed t.val :=
    ⟨t.property, safeCandidate62 rest 131072 seed (sourceBounds names limits)
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have actual := pin ran widthCandidate62_exact
  have words := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateValueWeights.first
    rest 131072 seed (source_memory (names := names) (by decide +kernel) probs)
  exact ⟨relabel names t.val, firstNarrow.transfer_trace (model rest) limits s t.val
      actual.ran actual.safe, target_memory (names := names) (by decide +kernel) words⟩

attribute [local irreducible] Kernels.candidate runCandidate73 relabel in
private theorem narrow_second (rest : Algebra Word) (s : State Word)
    (probs : MemoryAs s "candidate_vsoftmax_1" 132096 probabilityCell) :
    ∃ t, Trace (model rest) limits ((surface.drop 454).take 5) s t ∧
      MemoryAs t "candidate_vto_copy_34" 131072 (fun i => bf (packedWord i)) := by
  let names := secondNarrowNames
  let seed := relabel names.symm s
  let t := runCandidate73 rest 131072 seed
  have ran : Trace (model rest) (sourceBounds names limits) (widthCandidate73 131072).surfaceBody seed t.val :=
    ⟨t.property, safeCandidate73 rest 131072 seed (sourceBounds names limits)
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have actual := pin ran widthCandidate73_exact
  have words := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateValueWeights.second
    rest 131072 seed (source_memory (names := names) (by decide +kernel) probs)
  exact ⟨relabel names t.val, secondNarrow.transfer_trace (model rest) limits s t.val
      actual.ran actual.safe, target_memory (names := names) (by decide +kernel) words⟩

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

private theorem first_frame : ((surface.drop 350).take 5).all (avoids "candidate_vto_copy_22") = Bool.true :=
  by decide +kernel

private theorem second_frame : ((surface.drop 454).take 5).all (avoids "candidate_vto_copy_22") = Bool.true :=
  by decide +kernel

private theorem first_source :
    (surface.drop 350).take 5 ++ (surface.drop 355).take 8 = (surface.drop 350).take 13 := rfl

private theorem second_source :
    (surface.drop 454).take 5 ++ (surface.drop 459).take 8 = (surface.drop 454).take 13 := rfl

theorem first (rest : Algebra Word) (s : State Word)
    (probs : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell) (values : latent s) :
    ∃ t, Trace (model rest) limits ((surface.drop 350).take 13) s t ∧
      MemoryAs t "candidate_vmm_4" 524288 (fun i => bf (CandidateValueDots.rowWord i)) := by
  obtain ⟨a, castRun, narrowed⟩ := narrow_first rest s probs
  have saved : latent a := fun i live =>
    (preserved (model rest) "candidate_vto_copy_22" i _ first_frame s a castRun.ran).trans (values i live)
  obtain ⟨t, dot, words⟩ := CandidateValueDots.First.execute rest a narrowed saved
  exact ⟨t, pin (castRun.concat dot) first_source, words⟩

theorem second (rest : Algebra Word) (s : State Word)
    (probs : MemoryAs s "candidate_vsoftmax_1" 132096 probabilityCell) (values : latent s) :
    ∃ t, Trace (model rest) limits ((surface.drop 454).take 13) s t ∧
      MemoryAs t "candidate_vmm_6" 524288 (fun i => bf (CandidateValueDots.rowWord i)) := by
  obtain ⟨a, castRun, narrowed⟩ := narrow_second rest s probs
  have saved : latent a := fun i live =>
    (preserved (model rest) "candidate_vto_copy_22" i _ second_frame s a castRun.ran).trans (values i live)
  obtain ⟨t, dot, words⟩ := CandidateValueDots.Second.execute rest a narrowed saved
  exact ⟨t, pin (castRun.concat dot) second_source, words⟩

#axiomsClean narrow_first
#axiomsClean narrow_second
#axiomsClean first
#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateValuePaths
