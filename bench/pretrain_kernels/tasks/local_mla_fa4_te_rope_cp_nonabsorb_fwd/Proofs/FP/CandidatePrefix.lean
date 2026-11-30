import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidateProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.CandidatePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf tokens)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next keep)
open local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions (unshiftedAt unshifted)
open local_mla_fa4_te_rope_cp_absorb_fwd.SortPublish (sortedValues sortedIndices values indices)
open ProjectionSource (body machine)
open ReferenceSource (limits)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 20000000

structure Result (s : State Word) : Prop where
  projection : CandidateProjection.Result s
  rotaryPosition : unshiftedAt s
  sortedValues : sortedValues s
  sortedIndices : sortedIndices s

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (positionAt : local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.inputWords s)
    (unusedTail : ∀ i, 65536 ≤ i → s.mem local_mla_fa4_te_rope_cp_absorb_fwd.TokenReorder.target i = bf (tokens i)) :
    ∃ t, Trace (machine rest) limits (body.take 228) s t ∧ Result t := by
  let M := machine rest
  obtain ⟨a, ra, prepared⟩ := ProjectionSource.execute rest s input
  have posA : local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.inputWords a := fun i =>
    (preserved M local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.dataBuffer i.val _
      (by decide +kernel) s a ra.ran).trans (positionAt i)
  have tailA : ∀ i, 65536 ≤ i → a.mem local_mla_fa4_te_rope_cp_absorb_fwd.TokenReorder.target i = bf (tokens i) :=
    fun i hi => (preserved M local_mla_fa4_te_rope_cp_absorb_fwd.TokenReorder.target i _
      (by decide +kernel) s a ra.ran).trans (unusedTail i hi)
  obtain ⟨b, rb, reorder⟩ := SharedReorder.execute rest a posA (fun i hi => prepared.input i (by omega)) tailA
  have prepB : Prepared "candidate_" b :=
    { input := keep rb (by decide +kernel) prepared.input
      queryProjection := keep rb (by decide +kernel) prepared.queryProjection
      queryGain := keep rb (by decide +kernel) prepared.queryGain
      queryHeads := keep rb (by decide +kernel) prepared.queryHeads
      keyProjection := keep rb (by decide +kernel) prepared.keyProjection
      keyGain := keep rb (by decide +kernel) prepared.keyGain
      keyHeads := keep rb (by decide +kernel) prepared.keyHeads
      outputWeight := keep rb (by decide +kernel) prepared.outputWeight }
  obtain ⟨t, rt, projected⟩ := CandidateProjection.execute rest b prepB reorder.tokenInput
  have last := next 80 42 106 rb rt
  refine ⟨t, pin (ra.concat last) (List.take_add (l := body) (i := 80) (j := 148)).symm,
    ⟨projected, ?_, ?_, ?_⟩⟩
  · intro i
    exact (preserved M unshifted i.val _ (by decide +kernel) b t rt.ran).trans (reorder.angles i)
  · intro i
    exact (preserved M values i.val _ (by decide +kernel) b t rt.ran).trans (reorder.values i)
  · intro i
    exact (preserved M indices i.val _ (by decide +kernel) b t rt.ran).trans (reorder.indices i)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.CandidatePrefix
