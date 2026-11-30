import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePacked
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryCoefficients

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateTrigonometry

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_te_rope_thd_absorb_dx
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
private abbrev caps := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev slice (offset n : Nat) := (body.drop offset).take n
private abbrev forward := local_mla_fa4_te_rope_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev angles := local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate.surfaceBody

private theorem source :
    body.take 186 ++ (slice 186 25 ++ (slice 211 20 ++ (slice 231 25 ++
      (slice 256 20 ++ slice 276 302)))) = body.take 578 := rfl

private theorem from_finite {s : State Word} {r : RegionName} {coef : Nat → FP.Value .bf16}
    (memory : MemoryAs s r 8192 (fun i => bf (coef i)))
    (finite : ∀ i, ∃ sign magnitude, (coef i).decode = .finite sign magnitude) :
    FiniteMemory s r 8192 := fun i hi => by
  obtain ⟨sign, magnitude, bits⟩ := finite i
  exact ⟨coef i,memory i hi,sign,magnitude,bits⟩

theorem read (rest : Algebra Word) (s t : State Word)
    (actual : Trace (Models.candidateBackend rest) caps (body.take 578) s t) :
    RotaryCoefficients.FiniteCoefficients t := by
  let cfg := withKeyWidth (Models.candidateSeed rest)
  obtain ⟨a, initial, r0⟩ := split (pin actual source.symm)
  obtain ⟨b, anglesRun, r1⟩ := split r0
  obtain ⟨c, queryTrig, r2⟩ := split r1
  obtain ⟨d, queryBody, r3⟩ := split r2
  obtain ⟨e, keyTrig, tail⟩ := split r3
  obtain ⟨ang, checkedAngle, table⟩ := StandardAngles.execute (withSincos cfg) a
  have exactAngle : (forward.drop 186).take 25 = slice 186 25 := rfl
  have angleState := Option.some.inj ((pin checkedAngle exactAngle).ran.symm.trans anglesRun.ran)
  have tableB := angleState ▸ table
  obtain ⟨q, checkedQ, qc, qs⟩ := StandardTrig.query cfg b tableB
  have exactQ : (angles.drop 211).take 20 = slice 211 20 := rfl
  have qState := Option.some.inj ((pin checkedQ exactQ).ran.symm.trans queryTrig.ran)
  have qcos := qState ▸ qc
  have qsin := qState ▸ qs
  have tableD := keep (queryTrig.concat queryBody) (by decide +kernel) tableB
  obtain ⟨k, checkedK, kc, ks⟩ := StandardTrig.key cfg d tableD
  have exactK : (angles.drop 256).take 20 = slice 256 20 := rfl
  have kState := Option.some.inj ((pin checkedK exactK).ran.symm.trans keyTrig.ran)
  have kcos := kState ▸ kc
  have ksin := kState ▸ ks
  have afterQuery := queryBody.concat (keyTrig.concat tail)
  exact ⟨from_finite (keep afterQuery (by decide +kernel) qcos) StandardTrig.cosine_finite,
    from_finite (keep afterQuery (by decide +kernel) qsin) StandardTrig.sine_finite,
    from_finite (keep tail (by decide +kernel) kcos) StandardTrig.cosine_finite,
    from_finite (keep tail (by decide +kernel) ksin) StandardTrig.sine_finite⟩

#axiomsClean read

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateTrigonometry
