import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateSegmentGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.BackwardWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx
open CandidateScoreWiden (Segment backwardOffset)
open CandidateBackwardReplay (Ready keep_widen)
open GradientPoint

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

private abbrev limits := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds

private abbrev body := local_mla_fa4_absorb_varlen_dx.Kernels.candidate.surfaceBody

abbrev beforeKey (seg : Segment) := (body.drop (backwardOffset seg)).take 86
abbrev derivative (seg : Segment) := (body.drop (backwardOffset seg + 61)).take 25

abbrev keyValue (seg : Segment) := (body.drop (backwardOffset seg + 100)).take 23

private theorem derivativeLayout (seg : Segment) :
    OuterProduct.chunk seg ++ (GradientRowSum.chunk seg ++ (GradientProducts.chunk seg .response ++
      (Subtract.chunk seg ++ ProbabilityProduct.chunk seg))) = derivative seg := by
  cases seg <;> rfl

private theorem beforeLayout (seg : Segment) :
    CandidateBackwardReplay.chunk seg ++ derivative seg = beforeKey seg := by
  cases seg <;> rfl

private theorem dotLayout (seg : Segment) :
    GradientProducts.chunk seg .key ++ (ScaleKey.chunk seg ++ (NarrowKey.chunk seg ++
      (GradientProducts.chunk seg .value ++ NarrowValue.chunk seg))) = keyValue seg := by
  cases seg <;> rfl

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
theorem ofReady (rest : Algebra Word) (seg : Segment) (s : State Word) (data : Ready seg s) :
    ∃ e t, Trace (backend rest) limits (derivative seg) s e ∧
      Trace (backend rest) limits (keyValue seg) e t ∧ NarrowKey.Output seg t ∧ NarrowValue.Output seg t := by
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
  obtain ⟨j, kproduct, kwide⟩ := GradientProductRun.execute rest seg .key e
    (GradientProductInputs.heads Bool.true seg e
      (keep_widen through (by cases seg <;> decide +kernel) data.query)
      grad)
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
  have core := outer.concat (sum.concat (response.concat (sub.concat mul)))
  have dots := kproduct.concat (kscale.concat (kcast.concat vpath))
  exact ⟨e, t, pin core (derivativeLayout seg), pin dots (dotLayout seg),
    keep vpath (by cases seg <;> decide +kernel) knarrow, vnarrow⟩

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (inputs : CandidateBackwardReplay.Inputs s) :
    ∃ e t, Trace (backend rest) limits (beforeKey seg) s e ∧
      Trace (backend rest) limits (keyValue seg) e t ∧ NarrowKey.Output seg t ∧ NarrowValue.Output seg t := by
  obtain ⟨u, replay, data⟩ := CandidateBackwardReplay.execute rest seg s inputs
  obtain ⟨e, t, head, tail, key, value⟩ := ofReady rest seg u data
  exact ⟨e, t, pin (replay.concat head) (beforeLayout seg), tail, key, value⟩

#axiomsClean ofReady
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.BackwardWords
