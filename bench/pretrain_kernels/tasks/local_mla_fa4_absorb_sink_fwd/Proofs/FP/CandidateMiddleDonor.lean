import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate26MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate49MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidateFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateMiddleDonor

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (bounds write_frame keep bind_trace)
open NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidateFirst (masked scoreWrites)
open AbsorbKeyProjection (executeWordsCandidate26)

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

private theorem source :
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
  refine ⟨t, bind_trace (queryRun.concat (keyRun.concat normRun)) source, ?_⟩
  exact
    { query := keep (keyFrame.append normFrame) (by decide) query
      latent := keep normFrame (by decide) latent
      normalized := norm
      keyHeads := keep frame (by decide) packed.keyHeads }

structure Ready (s : State Word) : Prop where
  queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  absorbedQuery : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord
  keyLatent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))

private theorem source_rotations :
    (forward.drop 80).take 106 ++ (((forward.drop 186).take 35) ++
      (((forward.drop 221).take 35) ++ ((forward.drop 256).take 4))) =
      (forward.drop 80).take 180 := rfl

private theorem prepare (rest : Algebra Word) (s : State Word)
    (packed : ProjectionPrelude.Prepared "candidate_" s) :
    ∃ t, Trace (Model.backend rest) bounds ((forward.drop 80).take 180) s t ∧ Ready t := by
  let base := Model.before_key_width rest
  let primitive := Model.primitive rest
  obtain ⟨p, prepared, data⟩ := project base s packed
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryRotary.candidate base p data.query
  obtain ⟨k, keyRun, key, keyFrame⟩ := KeyRotary.candidate base q
    (keep queryFrame (by decide) data.latent)
  let rotations := queryFrame.append keyFrame
  obtain ⟨t, dot, absorbed, dotSaved⟩ := AbsorbedQuery.execute primitive bounds k
    (keep rotations (by decide) data.query) (keep rotations (by decide) data.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have dotFrame : Frames [("candidate_vbmm",1048576)] k t := write_frame dotSaved
  let frame := rotations.append dotFrame
  refine ⟨t, bind_trace (prepared.concat (queryRun.concat (keyRun.concat dot))) source_rotations, ?_⟩
  exact
    { queryRotation := keep (keyFrame.append dotFrame) (by decide) query
      keyRotation := keep dotFrame (by decide) key
      absorbedQuery := absorbed
      keyLatent := keep frame (by decide) data.normalized
      keyHeads := keep frame (by decide) data.keyHeads }

private theorem score_parts :
    (forward.drop 80).take 180 ++ (forward.drop 260).take 59 = (forward.drop 80).take 239 := rfl

theorem execute (rest : Algebra Word) (s : State Word) (packed : ProjectionPrelude.Prepared "candidate_" s) :
    ∃ t, Trace (Model.backend rest) bounds ((forward.drop 80).take 239) s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)) ∧ Ready t := by
  obtain ⟨p, prepared, data⟩ := prepare rest s packed
  obtain ⟨t, scored, scores, frame⟩ := masked (Model.before_key_width rest) p
    data.queryRotation data.keyRotation data.absorbedQuery data.keyLatent
  exact ⟨t, bind_trace (prepared.concat scored) score_parts, scores,
    ⟨keep frame (by decide) data.queryRotation, keep frame (by decide) data.keyRotation,
      keep frame (by decide) data.absorbedQuery, keep frame (by decide) data.keyLatent,
      keep frame (by decide) data.keyHeads⟩⟩

#axiomsClean project
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateMiddleDonor
