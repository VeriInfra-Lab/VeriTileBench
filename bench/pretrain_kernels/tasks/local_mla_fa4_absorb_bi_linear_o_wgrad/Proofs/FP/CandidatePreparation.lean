import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate26MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate49MatrixStep

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidatePreparation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Inputs bounds write_frame keep bind_trace)
open NormalizationWords (withKeyWidth)
open AbsorbKeyProjection (executeWordsCandidate26)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

abbrev forward :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

def preparation : List ComputeStmt :=
  forward.take 40 ++ ((forward.drop 45).take 30 ++ (forward.drop 80).take 180)

private structure Projected (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  normalized : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))

private theorem source :
    (forward.take 40 ++ (forward.drop 45).take 30) ++ (((forward.drop 80).take 57) ++
        (((forward.drop 137).take 8) ++
            ((forward.drop 145).take 41))) =
      (forward.take 40 ++ ((forward.drop 45).take 30 ++ (forward.drop 80).take 106)) := rfl

private theorem project (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (forward.take 40 ++ ((forward.drop 45).take 30 ++ (forward.drop 80).take 106))
      s t ∧ Projected t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨p, prepare, packed⟩ := ProjectionCandidate.prepare_without_output (withKeyWidth rest) s incoming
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
  refine ⟨t, bind_trace (prepare.concat (queryRun.concat (keyRun.concat normRun))) source, ?_⟩
  exact
    { query := keep (keyFrame.append normFrame) (by decide) query
      latent := keep normFrame (by decide) latent
      normalized := norm
      keyHeads := keep frame (by decide) packed.keyHeads }

structure Prepared (s : State Word) : Prop where
  queryRotation : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotation : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  absorbedQuery : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord
  keyLatent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))

private theorem source_rotations :
    (forward.take 40 ++ ((forward.drop 45).take 30 ++ (forward.drop 80).take 106)) ++ (((forward.drop 186).take 35) ++
      (((forward.drop 221).take 35) ++ ((forward.drop 256).take 4))) =
        preparation := rfl

theorem execute (rest : Algebra Word) (s : State Word) (incoming : Inputs s) :
    ∃ t, Trace (model (witnessRest (withKeyWidth rest))) bounds (preparation)
      s t ∧ Prepared t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨p, prepared, data⟩ := project rest s incoming
  obtain ⟨q, queryRun, query, queryFrame⟩ := QueryRotary.candidate rest p data.query
  obtain ⟨k, keyRun, key, keyFrame⟩ := KeyRotary.candidate rest q
    (keep queryFrame (by decide) data.latent)
  let rotations := queryFrame.append keyFrame
  obtain ⟨t, dot, absorbed, dotSaved⟩ := AbsorbedQuery.execute M bounds k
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

#axiomsClean project
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidatePreparation
