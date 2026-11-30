import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot79
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.HeadOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OutputProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OutputStage83

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateSuffixDonor

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model memory_preserve)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

structure Capacities (limits : RegionName → Nat) : Prop where
  probability : 131072 ≤ limits "candidate_vto_copy_29"
  latent : 131072 ≤ limits "candidate_vto_copy_19"
  firstValues : 524288 ≤ limits "candidate_vmm_4"
  secondValues : 524288 ≤ limits "candidate_vmm_6"
  joined : 1048576 ≤ limits "candidate_vcat_2"
  headWeights : 1048576 ≤ limits "candidate_vto_copy_5"
  headValues : 262144 ≤ limits "candidate_vbmm_3"
  outputWeights : 524288 ≤ limits "candidate_vto_copy_6"
  projected : 131072 ≤ limits "candidate_vmm_7"
  output : 131072 ≤ limits "out"

private theorem parts :
    (donor.drop 418).take 8 ++ (((donor.drop 426).take 5) ++ (((donor.drop 431).take 4) ++
      (((donor.drop 435).take 8) ++ ((donor.drop 443).take 4)))) = (donor.drop 418).take 29 := rfl

attribute [local irreducible] OutputStage80.evaluate in
private theorem concat_at (M : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (rows : Nat) (fit : rows ≤ 1048576) (complete : 4096 ≤ rows) (cap : Capacities limits)
    (input : ValueDot64.FirstValueRows s) :
    ∃ t, Trace (model M) limits (OutputStage80.code rows).surfaceBody s t ∧
      OutputStage80.ObservedRows t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_2" ∨ rows ≤ i → t.mem r i = s.mem r i) := by
  let t := OutputStage80.evaluate M rows s
  exact ⟨t.val, ⟨t.property, OutputStage80.safe M rows s limits
    cap.firstValues cap.secondValues fit (fit.trans cap.joined)⟩,
    OutputStage80.words M rows s input complete, OutputStage80.frame M rows s⟩

attribute [local irreducible] OutputStage83.evaluate in
private theorem finish_at (M : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (rows : Nat) (fit : rows ≤ 131072) (positive : 0 < rows) (cap : Capacities limits)
    (input : s.mem "candidate_vmm_7" 0 = bf plus16) :
    ∃ t, Trace (model M) limits (OutputStage83.code rows).surfaceBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let t := OutputStage83.evaluate M rows s
  exact ⟨t.val, ⟨t.property, OutputStage83.safe M rows s limits cap.projected fit (fit.trans cap.output)⟩,
    OutputStage83.words M rows s input positive⟩

theorem execute (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word) (cap : Capacities limits)
    (first : ValueDot64.FirstValueRows s)
    (headWeights : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
      bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits ((donor.drop 418).take 29) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, dot, frame⟩ := ValueDot79.execute rest limits s cap.probability cap.latent cap.secondValues
  have firstValues : ValueDot64.FirstValueRows a := fun g l =>
    (frame "candidate_vmm_4" _ (Or.inl (by decide))).trans (first g l)
  obtain ⟨j, joined, joinedWords, joinedFrame⟩ := concat_at rest limits a 1048576
    (Nat.le_refl _) (by decide) cap firstValues
  have joinedRun : Trace (model rest) limits ((donor.drop 426).take 5) a j :=
    OutputStage80.code_exact ▸ joined
  have savedWeights : MemoryAs j "candidate_vto_copy_5" 1048576 _ :=
    memory_preserve joinedFrame (by decide) (memory_preserve frame (by decide) headWeights)
  obtain ⟨h, headRun, headRows, headFrame⟩ := HeadOutput.execute rest limits j joinedWords savedWeights
    cap.joined cap.headWeights cap.headValues
  have savedOutput : MemoryAs h "candidate_vto_copy_6" 524288 _ :=
    memory_preserve headFrame (by decide)
      (memory_preserve joinedFrame (by decide) (memory_preserve frame (by decide) outputWeights))
  obtain ⟨o, outputRun, _, observed⟩ := OutputProjection.runOutputCandidate76 rest limits h headRows savedOutput
    cap.headValues cap.outputWeights cap.projected
  obtain ⟨t, copied, final⟩ := finish_at rest limits o 131072 (Nat.le_refl _) (by decide) cap observed
  have stored : Trace (model rest) limits ((donor.drop 443).take 4) o t :=
    OutputStage83.code_exact ▸ copied
  rw [← parts]
  exact ⟨t, dot.concat (joinedRun.concat (headRun.concat (outputRun.concat stored))), final⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateSuffixDonor
