import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate26MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidatePreparationSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateAttentionInput

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (bounds write_frame keep bind_trace)
open NormalizationWords (withKeyWidth)
open AbsorbKeyProjection (executeWordsCandidate26)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private abbrev forward :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private structure Projected (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  normalized : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

private theorem projection_source :
    ((forward.drop 80).take 57) ++ (((forward.drop 137).take 8) ++
      ((forward.drop 145).take 41)) = (forward.drop 80).take 106 := rfl

private theorem project (rest : Algebra Word) (p : State Word)
    (packed : ProjectionPrelude.Prepared "candidate_" p) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds ((forward.drop 80).take 106)
      p t ∧ Projected t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryCandidate.execute rest p
    packed.queryWeight packed.queryGain packed.queryHeads packed.tokens
  have keyProjection : MemoryAs p "candidate_vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    intro i inside
    have cell := packed.keyWeight i inside
    by_cases active : i / 512 < 512 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using cell
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using cell
  obtain ⟨k, keyRun, keySaved, latent⟩ := executeWordsCandidate26 M bounds q
    (keep queryFrame (by decide) packed.tokens) (keep queryFrame (by decide) keyProjection)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyFrame : Frames [("candidate_vmm_2",147456)] q k := write_frame keySaved
  have preparedFrame := queryFrame.append keyFrame
  obtain ⟨t, normRun, norm, normFrame⟩ := KeyNormalization.candidate rest k latent
    (keep preparedFrame (by decide) packed.keyGain)
  let frame := preparedFrame.append normFrame
  refine ⟨t, bind_trace (queryRun.concat (keyRun.concat normRun)) projection_source, ?_⟩
  exact
    { query := keep (keyFrame.append normFrame) (by decide) query
      latent := keep normFrame (by decide) latent
      normalized := norm
      keyHeads := keep frame (by decide) packed.keyHeads
      outputWeight := keep frame (by decide) packed.outputWeight }

structure Ready (s : State Word) : Prop where
  queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  keyLatent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

private abbrev names := CandidatePreparationSource.names
private abbrev arithmetic := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.backend
private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds

private theorem source_rotations :
    (forward.drop 80).take 106 ++ ((forward.drop 186).take 35 ++ (forward.drop 221).take 35) =
      (forward.drop 80).take 176 := rfl

private theorem rename_inputs {s : State Word} (p : ProjectionPrelude.Prepared "candidate_" s) :
    ProjectionPrelude.Prepared "candidate_" (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) p.tokens,
    source_memory (names := names) (by decide +kernel) p.queryWeight,
    source_memory (names := names) (by decide +kernel) p.queryGain,
    source_memory (names := names) (by decide +kernel) p.queryHeads,
    source_memory (names := names) (by decide +kernel) p.keyWeight,
    source_memory (names := names) (by decide +kernel) p.keyGain,
    source_memory (names := names) (by decide +kernel) p.keyHeads,
    source_memory (names := names) (by decide +kernel) p.outputWeight⟩

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (packed : ProjectionPrelude.Prepared "candidate_" s) :
    ∃ t, Trace (arithmetic rest) limits ((SourceLayout.candidate.drop 90).take 176) s t ∧ Ready t := by
  let initial := relabel names.symm s
  let base := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.before_key_width rest
  obtain ⟨p, prepared, data⟩ := project base initial (rename_inputs packed)
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryRotary.candidate base p data.query
  obtain ⟨k, keyRun, key, keyFrame⟩ := KeyRotary.candidate base q
    (keep queryFrame (by decide) data.latent)
  let frame := queryFrame.append keyFrame
  have ran := bind_trace (prepared.concat (queryRun.concat keyRun)) source_rotations
  exact ⟨relabel names k, CandidatePreparationSource.transport (arithmetic rest) s k ran,
    ⟨target_memory (names := names) (by decide +kernel) (keep keyFrame (by decide) query),
      target_memory (names := names) (by decide +kernel) key,
      target_memory (names := names) (by decide +kernel) (keep frame (by decide) data.query),
      target_memory (names := names) (by decide +kernel) (keep frame (by decide) data.normalized),
      target_memory (names := names) (by decide +kernel) (keep frame (by decide) data.keyHeads),
      target_memory (names := names) (by decide +kernel) (keep frame (by decide) data.outputWeight)⟩⟩

#axiomsClean projection_source
#axiomsClean project
#axiomsClean source_rotations
#axiomsClean rename_inputs
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateAttentionInput
