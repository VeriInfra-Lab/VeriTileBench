import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseParameterExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseQuery.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceSparseQuery.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateRotaryAndAbsorption
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseQueryPrefix

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection (executeWordsCandidate26)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.ProjectionPrelude (region bounds keep write_frame bind_trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 20000000
attribute [local irreducible] relabel

abbrev backend (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))
private abbrev sourceOffset := CandidateSparseQuery.slice CandidateSparseQuery.donorBody

structure Inputs (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "candidate_vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912
    (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf ScoreWitness.keyLatent)

structure Rotated (scratch : String) (latent : RegionName) (s : State Word) : Prop where
  query : MemoryAs s (region scratch "vmm_1") 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  queryRotary : MemoryAs s (region scratch "vcat") 131072 (fun _ => bf plus16)
  keyRotary : MemoryAs s (region scratch "vcat_1") 16384 (fun _ => bf plus16)
  normalized : MemoryAs s latent 131072 (fun _ => bf ScoreWitness.keyLatent)
  raw : MemoryAs s (region scratch "vmm_2") 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))

structure Ready (scratch : String) (s : State Word) : Prop where
  rotation : Rotated scratch (region scratch "vto_copy_20") s
  keyHeads : MemoryAs s (region scratch "vto_copy_16") 1048576
    (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s (region scratch "vto_copy_6") 524288
    (fun i => bf (SparseGradientProjection.projectedWeight i))

private theorem layout :
    sourceOffset 80 57 ++ (sourceOffset 137 8 ++ (sourceOffset 145 41 ++
      (sourceOffset 186 35 ++ sourceOffset 221 35))) = sourceOffset 80 176 := rfl

private theorem run_queries (rest : Algebra Word) (s : State Word) (packed : Inputs s) :
    ∃ t, Trace (backend rest) bounds (sourceOffset 80 176) s t ∧
      Rotated "candidate_" "candidate_vto_copy_19" t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryCandidate.execute rest s
    packed.queryWeight packed.queryGain packed.queryHeads packed.tokens
  have keyProjection : MemoryAs s "candidate_vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    intro i inside
    have word := packed.keyWeight i inside
    by_cases active : i / 512 < 512 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using word
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using word
  obtain ⟨k, keyRun, keySaved, latent⟩ := executeWordsCandidate26 M bounds q
    (keep queryFrame (by decide) packed.tokens) (keep queryFrame (by decide) keyProjection)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyFrame : Frames [("candidate_vmm_2",147456)] q k := write_frame keySaved
  obtain ⟨n, normRun, norm, normFrame⟩ := KeyNormalization.candidate rest k latent
    (keep (queryFrame.append keyFrame) (by decide) packed.keyGain)
  have normalizedFrame := keyFrame.append normFrame
  obtain ⟨a, qr, qRot, qSaved⟩ := QueryRotary.candidate rest n (keep normalizedFrame (by decide) query)
  obtain ⟨t, kr, kRot, kSaved⟩ := KeyRotary.candidate rest a
    (keep (normFrame.append qSaved) (by decide) latent)
  have rotationFrame := qSaved.append kSaved
  exact ⟨t, pin (queryRun.concat (keyRun.concat (normRun.concat (qr.concat kr)))) layout,
    ⟨keep (normalizedFrame.append rotationFrame) (by decide) query,
      keep kSaved (by decide) qRot, kRot, keep rotationFrame (by decide) norm,
      keep (normFrame.append rotationFrame) (by decide) latent⟩⟩

private abbrev prepNames := CandidateSparsePrepare.names
private abbrev queryNames := CandidateSparseQuery.names
private abbrev referenceNames := ReferenceSparseQuery.names

private theorem align {s : State Word} {n : Nat} {r : RegionName} {word : Nat → Cell Word}
    (same : queryNames.regions r = prepNames.regions r)
    (words : MemoryAs (relabel prepNames.symm s) r n word) :
    MemoryAs (relabel queryNames.symm s) r n word := by
  have actual := target_memory (names := prepNames) rfl words
  rw [relabel_inverse prepNames s] at actual
  exact source_memory (names := queryNames) same actual

private theorem keep_actual {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M BufferBounds.bounds code s t) (frame : code.all (avoids r) = Bool.true)
    (words : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code frame s t ran.ran).trans (words i inside)

theorem candidate (rest : Algebra Word) (s : State Word) (input : SparseCandidateParameters.Inputs s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (Kernels.candidate.surfaceBody.take 256) s t ∧
      Ready "candidate_" t := by
  obtain ⟨a, prep, packed, wo⟩ := SparseParameterExecution.candidate (withKeyWidth rest) s input
  have shape : Inputs (relabel queryNames.symm a) :=
    ⟨align rfl packed.tokens, align rfl packed.queryWeight, align rfl packed.queryGain,
      align rfl packed.queryHeads, align rfl packed.keyWeight, align rfl packed.keyGain⟩
  obtain ⟨t, ran, data⟩ := run_queries rest (relabel queryNames.symm a) shape
  have block := CandidateSparseQuery.Block.transport (backend rest) a t ran
  have boundary : relabel prepNames (relabel prepNames.symm a) = a := relabel_inverse prepNames a
  have keyCoefficients := target_memory (names := prepNames)
    (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_16") (by decide +kernel) packed.keyHeads
  rw [boundary] at keyCoefficients
  exact ⟨relabel queryNames t, concatenate_prefix (body := Kernels.candidate.surfaceBody)
    (offset := 80) (count := 176) prep block,
    ⟨⟨target_memory (names := queryNames) rfl data.query,
       target_memory (names := queryNames) rfl data.queryRotary,
       target_memory (names := queryNames) rfl data.keyRotary,
       target_memory (names := queryNames) (by decide +kernel) data.normalized,
       target_memory (names := queryNames) rfl data.raw⟩,
     keep_actual block (by decide +kernel) keyCoefficients,
     keep_actual block (by decide +kernel) wo⟩⟩

theorem original (rest : Algebra Word) (s : State Word) (input : SparseCandidateParameters.Inputs s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (Kernels.original.surfaceBody.take 256) s t ∧
      Ready "" t := by
  obtain ⟨t, ran, data⟩ := candidate rest (relabel referenceNames.symm s)
    ⟨source_memory (names := referenceNames) rfl input.wq,
     source_memory (names := referenceNames) rfl input.gq,
     source_memory (names := referenceNames) rfl input.projQ,
     source_memory (names := referenceNames) rfl input.wk,
     source_memory (names := referenceNames) rfl input.gk,
     source_memory (names := referenceNames) rfl input.projK,
     source_memory (names := referenceNames) rfl input.wo,
     source_memory (names := referenceNames) rfl input.tokens⟩
  exact ⟨relabel referenceNames t, ReferenceSparseQuery.Block.transport (backend rest) s t ran,
    ⟨⟨target_memory (names := referenceNames) (by decide +kernel) data.rotation.query,
       target_memory (names := referenceNames) (by decide +kernel) data.rotation.queryRotary,
       target_memory (names := referenceNames) (by decide +kernel) data.rotation.keyRotary,
       target_memory (names := referenceNames) (by decide +kernel) data.rotation.normalized,
       target_memory (names := referenceNames) (by decide +kernel) data.rotation.raw⟩,
     target_memory (names := referenceNames) (by decide +kernel) data.keyHeads,
     target_memory (names := referenceNames) (by decide +kernel) data.outputWeight⟩⟩

#axiomsClean original
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseQueryPrefix
