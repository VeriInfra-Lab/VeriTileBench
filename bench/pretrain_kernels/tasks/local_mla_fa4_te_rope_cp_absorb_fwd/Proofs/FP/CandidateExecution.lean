import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.OutputJoins
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.FirstPanel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.Span450
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TailExecution.Span625
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Matrix.Slice1416
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1389
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.FinalGather

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (slice limits)
open ProjectionSource (body machine)
open CandidatePrefix (next keep)
open Matrix.Slice557
open Matrix.Slice1416
open Pointwise.Slice583
open Pointwise.Slice1389
open OutputJoins (first_value_join join_heads)

noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 21000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

private theorem surface (reuse : Bool) : (body reuse).take 1433 = body reuse := by
  cases reuse <;> rfl

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (input : ProjectionPrelude.Inputs s) (positions : RankLoop.inputWords s) :
    ∃ t, Trace (machine rest) (limits reuse) (body reuse) s t ∧ t.mem "out" 0 = bf plus16 := by
  let m := AngleWords.base rest
  obtain ⟨a, ra, initial⟩ := CandidatePrefix.execute rest reuse s input positions
  obtain ⟨b, rb, query, latent, key⟩ := RotaryPrefix.execute rest reuse a initial
  have projectedB : ProjectedRun.Result "candidate_" b :=
    { query := keep rb (by cases reuse <;> decide +kernel) initial.projection.query
      latent := keep rb (by cases reuse <;> decide +kernel) initial.projection.latent
      normalized := keep rb (by cases reuse <;> decide +kernel) initial.projection.normalized
      keyHeads := keep rb (by cases reuse <;> decide +kernel) initial.projection.keyHeads
      outputWeight := keep rb (by cases reuse <;> decide +kernel) initial.projection.outputWeight }
  obtain ⟨c, rc, rotaryScores, latentScores⟩ := FirstPanel.pack_and_score rest reuse b projectedB query latent key
  obtain ⟨d, rd, probability⟩ := FirstPanel.probabilities rest reuse c rotaryScores latentScores
  have latentD : KeyReorder.Latent d KeyReorder.output := fun i hi lane =>
    (preserved (machine rest) KeyReorder.output i _ (by cases reuse <;> decide +kernel) b d
      (next 363 36 43 rc rd).ran).trans (latent i hi lane)
  obtain ⟨e, re, firstValues⟩ := Matrix.FirstPanel.At442.execute_weighted m reuse d probability latentD
  obtain ⟨f, rf⟩ := TailExecution.Span450.execute m reuse e
  have firstF : Matrix.FirstPanel.At442.FirstValueRows f := fun g i =>
    (preserved (machine rest) "candidate_vmm_4" (g.val * 6144 + i.val) _
      (by cases reuse <;> decide +kernel) e f rf.ran).trans (firstValues g i)
  let g := (At616.evaluate m 131072 reuse f).val
  have rg := At616.evaluate_trace m reuse f
  have firstG := first_value_join rest 131072 reuse f (by decide) firstF
  have at399 := next 228 135 36 rb rc
  have at442 := next 228 171 43 at399 rd
  have at450 := next 228 214 8 at442 re
  have at616 := next 228 222 166 at450 rf
  have at621 := next 228 388 5 at616 rg
  obtain ⟨h, rh, heads, _⟩ := At621.execute_formed m reuse g firstG
    (keep at621 (by cases reuse <;> decide +kernel) initial.projection.keyHeads)
  obtain ⟨j, rj⟩ := TailExecution.Span625.execute m reuse h
  have headsJ : At621.FirstRows j := fun head i =>
    (preserved (machine rest) "candidate_vbmm_6" (head.val * 4096 + i.val) _
      (by cases reuse <;> decide +kernel) h j rj.ran).trans (heads head i)
  let k := (At1411.evaluate m 131072 reuse j).val
  have rk := At1411.evaluate_trace m reuse j
  have headK := join_heads rest 131072 reuse j (by decide) headsJ
  have at625 := next 228 393 4 at621 rh
  have at1411 := next 228 397 786 at625 rj
  have at1416 := next 228 1183 5 at1411 rk
  obtain ⟨v, rv, zero⟩ := At1416.execute_zero m reuse k headK
    (keep at1416 (by cases reuse <;> decide +kernel) initial.projection.outputWeight)
  have at1424 := next 228 1188 8 at1416 rv
  have inv : SortPublish.sortedIndices v := fun i =>
    (preserved (machine rest) SortPublish.indices i.val _ (by cases reuse <;> decide +kernel)
      a v at1424.ran).trans (initial.sortedIndices i)
  obtain ⟨t, rt, first⟩ := FinalGather.execute m reuse v zero inv
  have at1433 := next 228 1196 9 at1424 rt
  exact ⟨t, pin (pin (ra.concat at1433) (List.take_add (l := body reuse) (i := 228) (j := 1205)).symm)
    (surface reuse), first⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.CandidateExecution
