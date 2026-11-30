import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkCandidate77OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.CandidateSuffix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (FirstHeadRows MemoryAs bf weight16 model)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
  (widthCandidate77 runCandidate77 safeCandidate77 stageWordsCandidate77)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 13000000

structure Capacity (limits : RegionName → Nat) : Prop where
  weights : 131072 ≤ limits "candidate_vto_copy_29"
  values : 262144 ≤ limits "candidate_vbmm_1"
  firstProduct : 131072 ≤ limits "candidate_vbmm_3"
  secondProduct : 131072 ≤ limits "candidate_vbmm_5"
  joined : 262144 ≤ limits "candidate_vcat_6"
  outputWeights : 524288 ≤ limits "candidate_vto_copy_6"
  outputProduct : 131072 ≤ limits "candidate_vmm_3"
  output : 131072 ≤ limits "out"

private theorem publish_source :
    (widthCandidate77 131072).surfaceBody = (Kernels.candidate.surfaceBody.drop 429).take 4 := rfl

attribute [local irreducible] runCandidate77 in
private theorem publish_at (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (positive : 0 < rows)
    (ready : 131072 ≤ limits "candidate_vmm_3") (store : rows ≤ limits "out")
    (word : s.mem "candidate_vmm_3" 0 = bf plus16) :
    ∃ t, Trace (model rest) limits (widthCandidate77 rows).surfaceBody s t ∧
      t.mem "out" 0 = bf plus16 := by
  let t := runCandidate77 rest rows s
  exact ⟨t.val, ⟨t.property, safeCandidate77 rest rows s limits ready fit store⟩,
    stageWordsCandidate77 rest rows s positive word⟩

private theorem publish (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (capacity : Capacity limits) (word : s.mem "candidate_vmm_3" 0 = bf plus16) :
    ∃ t, Trace (model rest) limits ((Kernels.candidate.surfaceBody.drop 429).take 4) s t ∧
      t.mem "out" 0 = bf plus16 := by
  rw [← publish_source]
  exact publish_at rest limits s 131072 (Nat.le_refl _) (by decide)
    capacity.outputProduct capacity.output word

theorem execute (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (capacity : Capacity limits)
    (weights : FirstHeadRows s "candidate_vto_copy_29" 8 (fun j => bf (weight16 j)))
    (values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16))
    (first : FirstHeadRows s "candidate_vbmm_3" 8 (fun _ => bf plus16))
    (outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits (Kernels.candidate.surfaceBody.drop 412) s t ∧
      t.mem "out" 0 = bf plus16 := by
  obtain ⟨value, ranValue, _, valueFrame⟩ :=
    CandidateProjection.execute_second_value rest limits s weights values
      capacity.weights capacity.values capacity.secondProduct
  have keptFirst : FirstHeadRows value "candidate_vbmm_3" 8 (fun _ => bf plus16) := by
    intro g i
    exact (valueFrame "candidate_vbmm_3" _ (by decide)).trans (first g i)
  obtain ⟨joined, ranJoin, words, joinFrame⟩ := CandidateProjection.execute_concat
    rest limits value keptFirst capacity.firstProduct capacity.secondProduct capacity.joined
  have keptWeights : MemoryAs joined "candidate_vto_copy_6" 524288 (fun _ => bf plus16) := by
    intro i inside
    exact (joinFrame "candidate_vto_copy_6" i (by decide)).trans
      ((valueFrame "candidate_vto_copy_6" i (by decide)).trans (outputWeights i inside))
  obtain ⟨projected, ranProjection, result⟩ := CandidateProjection.execute_projection
    rest limits joined words keptWeights capacity.joined capacity.outputWeights capacity.outputProduct
  obtain ⟨output, ranPublish, observed⟩ := publish rest limits projected capacity result
  have source :
      (Kernels.candidate.surfaceBody.drop 412).take 4 ++
        ((Kernels.candidate.surfaceBody.drop 416).take 5 ++
          ((Kernels.candidate.surfaceBody.drop 421).take 8 ++
            (Kernels.candidate.surfaceBody.drop 429).take 4)) =
          Kernels.candidate.surfaceBody.drop 412 := rfl
  exact ⟨output, source ▸ ranValue.concat (ranJoin.concat (ranProjection.concat ranPublish)), observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.CandidateSuffix
