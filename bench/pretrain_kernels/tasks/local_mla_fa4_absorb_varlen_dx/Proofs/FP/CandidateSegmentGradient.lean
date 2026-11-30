import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientProductInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientRowSum
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientPoint.Subtract
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientPoint.ScaleQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientPoint.NarrowQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientPoint.ScaleKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientPoint.NarrowKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientPoint.NarrowValue

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateSegmentGradient

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open CandidateScoreWiden (Segment backwardOffset)
open CandidateBackwardReplay (Ready keep_widen)
open GradientPoint

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

private abbrev limits := BufferBounds.bounds

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (backwardOffset seg + 61)).take 62

structure Result (seg : Segment) (s : State Word) : Prop where
  query : NarrowQuery.Output seg s
  key : NarrowKey.Output seg s
  value : NarrowValue.Output seg s

private theorem layout (seg : Segment) :
    OuterProduct.chunk seg ++ (GradientRowSum.chunk seg ++ (GradientProducts.chunk seg .response ++
      (Subtract.chunk seg ++ (ProbabilityProduct.chunk seg ++ (GradientProducts.chunk seg .query ++
        (ScaleQuery.chunk seg ++ (NarrowQuery.chunk seg ++ (GradientProducts.chunk seg .key ++
          (ScaleKey.chunk seg ++ (NarrowKey.chunk seg ++ (GradientProducts.chunk seg .value ++
            NarrowValue.chunk seg))))))))))) = chunk seg := by
  cases seg <;> rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word) (data : Ready seg s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Result seg t := by
  obtain ⟨a, outer, tensor⟩ := OuterProduct.execute rest seg s
    (by cases seg <;> exact data.upstream) (by cases seg <;> exact data.outputWord)
  obtain ⟨b, sum, rows⟩ := GradientRowSum.execute rest seg a tensor
  have through := outer.concat sum
  obtain ⟨c, response, responseZero⟩ := GradientProductRun.execute rest seg .response b
    (GradientProductInputs.response seg b (keep through (by cases seg <;> decide +kernel) data.upstream)
      (keep through (by cases seg <;> decide +kernel) data.value))
  obtain ⟨d, sub, centered⟩ := Subtract.execute rest seg c
    (by cases seg <;> exact responseZero)
    (by cases seg <;> exact keep response (by decide +kernel) rows)
  have through := outer.concat (sum.concat (response.concat sub))
  obtain ⟨e, mul, grad⟩ := ProbabilityProduct.execute rest seg d
    (keep through (by cases seg <;> decide +kernel) data.exponent) centered
  have through := through.concat mul
  obtain ⟨f, qproduct, qwide⟩ := GradientProductRun.execute rest seg .query e
    (GradientProductInputs.heads Bool.false seg e
      (keep_widen through (by cases seg <;> decide +kernel) data.key) grad)
  obtain ⟨g, qscale, qscaled⟩ := ScaleQuery.execute rest seg f (by cases seg <;> exact qwide)
  obtain ⟨h, qcast, qnarrow⟩ := NarrowQuery.execute rest seg g (by cases seg <;> exact qscaled)
  have qpath := qproduct.concat (qscale.concat qcast)
  have through := through.concat qpath
  obtain ⟨j, kproduct, kwide⟩ := GradientProductRun.execute rest seg .key h
    (GradientProductInputs.heads Bool.true seg h
      (keep_widen through (by cases seg <;> decide +kernel) data.query)
      (keep qpath (by cases seg <;> decide +kernel) grad))
  obtain ⟨k, kscale, kscaled⟩ := ScaleKey.execute rest seg j (by cases seg <;> exact kwide)
  obtain ⟨l, kcast, knarrow⟩ := NarrowKey.execute rest seg k (by cases seg <;> exact kscaled)
  have kpath := kproduct.concat (kscale.concat kcast)
  have through := through.concat kpath
  obtain ⟨m, vproduct, vwide⟩ := GradientProductRun.execute rest seg .value l
    (GradientProductInputs.values seg l
      (keep through (by cases seg <;> decide +kernel) data.exponent)
      (keep through (by cases seg <;> decide +kernel) data.upstream))
  obtain ⟨t, vcast, vnarrow⟩ := NarrowValue.execute rest seg m (by cases seg <;> exact vwide)
  have vpath := vproduct.concat vcast
  have trace := outer.concat (sum.concat (response.concat (sub.concat (mul.concat
    (qproduct.concat (qscale.concat (qcast.concat (kproduct.concat (kscale.concat
      (kcast.concat vpath))))))))))
  have query := keep (kpath.concat vpath) (by cases seg <;> decide +kernel) qnarrow
  have key := keep vpath (by cases seg <;> decide +kernel) knarrow
  exact ⟨t, pin trace (layout seg), ⟨query, key, vnarrow⟩⟩

#axiomsClean layout
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateSegmentGradient
