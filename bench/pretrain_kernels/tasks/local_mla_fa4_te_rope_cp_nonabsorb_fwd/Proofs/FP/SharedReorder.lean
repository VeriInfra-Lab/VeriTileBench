import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.SharedReorder

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf tokens)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open local_mla_fa4_te_rope_cp_absorb_fwd.ProjectionSource (machine)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next keep)
open local_mla_fa4_te_rope_cp_absorb_fwd.Positions (width)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 19000000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers

private abbrev old := local_mla_fa4_te_rope_cp_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev source := local_mla_fa4_te_rope_cp_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev limit := local_mla_fa4_te_rope_cp_nonabsorb_fwd.BufferBounds.bounds
private abbrev earlier := local_mla_fa4_te_rope_cp_absorb_fwd.BufferBounds.bounds

private def ports : List RegionName :=
  [BuildPositions.joined, BuildPositions.shifted, BuildPositions.indexed, BuildPositions.unshifted,
   RankLoop.dataBuffer, SortPublish.values, SortPublish.indices, "input0", TokenReorder.target]

private theorem capacity (r : RegionName) (member : r ∈ ports) : earlier r = limit r := by
  have all : ports.all (fun r => decide (earlier r = limit r)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r member)

private theorem compatible (M : Algebra Word) : Transfers M earlier limit (slice old 80 42) := by
  prove_bound_transfer capacity

private theorem exact_source : slice old 80 42 = slice source 80 42 := rfl

structure Result (s : State Word) : Prop where
  angles : BuildPositions.unshiftedAt s
  values : SortPublish.sortedValues s
  indices : SortPublish.sortedIndices s
  tokenInput : MemoryAs s TokenReorder.target 131072 (fun i => bf (tokens i))

theorem execute (rest : Algebra Word) (s : State Word) (positions : RankLoop.inputWords s)
    (input : MemoryAs s "input0" 65536 (fun i => bf (tokens i)))
    (unusedTail : ∀ i, 65536 ≤ i → s.mem TokenReorder.target i = bf (tokens i)) :
    ∃ t, Trace (machine rest) limit (slice source 80 42) s t ∧ Result t := by
  let M := machine rest
  obtain ⟨a, ra, joined, frameA⟩ := BuildPositions.concatenate.execute M Bool.false s
  obtain ⟨b, rb, shifted, frameB⟩ := BuildPositions.addOffset.execute M Bool.false a joined
  have positionsB : RankLoop.inputWords b := fun i =>
    (frameB RankLoop.dataBuffer i.val (by decide)).trans
      ((frameA RankLoop.dataBuffer i.val (by decide)).trans (positions i))
  obtain ⟨c, rc, sorted, indices⟩ := CandidatePrefix.sort M Bool.false b positionsB
  have positionsC : RankLoop.inputWords c := fun i =>
    (preserved M RankLoop.dataBuffer i.val _ (by decide +kernel) b c rc.ran).trans (positionsB i)
  have shiftedC : BuildPositions.shiftedAt c := fun i =>
    (preserved M BuildPositions.shifted i.val _ (by decide +kernel) b c rc.ran).trans (shifted i)
  obtain ⟨d, rd, gathered, frameD⟩ := BuildPositions.gather.execute M Bool.false c shiftedC positionsC
  obtain ⟨e, re, angles, frameE⟩ := BuildPositions.subtractOffset.execute M Bool.false d gathered
  have positionsE : RankLoop.inputWords e := fun i =>
    (frameE RankLoop.dataBuffer i.val (by decide)).trans
      ((frameD RankLoop.dataBuffer i.val (by decide)).trans (positionsC i))
  have throughPositions := next 80 33 4 (next 80 29 4 (next 80 8 21 (next 80 4 4 ra rb) rc) rd) re
  have tailE : ∀ i, 65536 ≤ i → e.mem TokenReorder.target i = bf (tokens i) := fun i hi =>
    (preserved M TokenReorder.target i _ (by decide +kernel) s e throughPositions.ran).trans (unusedTail i hi)
  obtain ⟨t, rt, data, frameT⟩ := TokenReorder.execute_with_tail rest Bool.false e positionsE
    (keep throughPositions (by decide +kernel) input) tailE
  have combinedTrace : Trace M earlier (slice old 80 42) s t := next 80 37 5 throughPositions rt
  have output : Trace M limit (slice source 80 42) s t :=
    pin ⟨combinedTrace.ran, trace _ _ _ _ (compatible M) _ combinedTrace.safe⟩ exact_source
  have tail := next 109 8 5 (next 109 4 4 rd re) rt
  refine ⟨t, output, ⟨?_, ?_, ?_, data⟩⟩
  · intro i
    exact (frameT BuildPositions.unshifted i.val (by decide)).trans (angles i)
  · intro i
    exact (preserved M SortPublish.values i.val _ (by decide +kernel) c t tail.ran).trans (sorted i)
  · intro i
    exact (preserved M SortPublish.indices i.val _ (by decide +kernel) c t tail.ran).trans (indices i)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.SharedReorder
