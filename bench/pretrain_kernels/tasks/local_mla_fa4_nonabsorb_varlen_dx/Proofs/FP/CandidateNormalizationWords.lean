import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateProjectedRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateNormalizationWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model sixteen16 sixteen32 inverse16 initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 19500000

private abbrev limits := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev code := SourceLayout.candidateBody Bool.false
private abbrev slice (start length : Nat) := (code.drop start).take length

private theorem source :
    (QueryNormSquare.code 32768).surfaceBody ++
      (QueryNormMean.code 128).surfaceBody ++
      (QueryNormEpsilon.code 128).surfaceBody ++
      (QueryNormInverseRoot.code 128).surfaceBody = slice 93 21 := rfl

attribute [local irreducible]
  QueryNormSquare.evaluate QueryNormMean.evaluate
  QueryNormEpsilon.evaluate QueryNormInverseRoot.evaluate in
theorem inverse_root (M : Algebra Word) (s0 : State Word)
    (widened : MemoryAs s0 "candidate_vto_copy_20" 32768 (fun _ => fp sixteen32)) :
    ∃ t, Trace (model M) limits (slice 93 21) s0 t ∧
      MemoryAs t "candidate_vrsqrt" 128 (fun _ => fp inverse16) := by
  let p1 := QueryNormSquare.evaluate M 32768 s0
  let s1 := p1.val
  have run1 : Trace (model M) limits (QueryNormSquare.code 32768).surfaceBody s0 s1 :=
    ⟨p1.property, QueryNormSquare.safe M 32768 s0 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w1 := QueryNormSquare.readback M 32768 s0 (by decide) widened
  let p2 := QueryNormMean.evaluate M 128 s1
  let s2 := p2.val
  have run2 : Trace (model M) limits (QueryNormMean.code 128).surfaceBody s1 s2 :=
    ⟨p2.property, QueryNormMean.safe M 128 s1 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w2 := QueryNormMean.readback M 128 s1 (by decide) w1
  let p3 := QueryNormEpsilon.evaluate M 128 s2
  let s3 := p3.val
  have run3 : Trace (model M) limits (QueryNormEpsilon.code 128).surfaceBody s2 s3 :=
    ⟨p3.property, QueryNormEpsilon.safe M 128 s2 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w3 := QueryNormEpsilon.readback M 128 s2 (by decide) w2
  let p4 := QueryNormInverseRoot.evaluate M 128 s3
  let s4 := p4.val
  have run4 : Trace (model M) limits (QueryNormInverseRoot.code 128).surfaceBody s3 s4 :=
    ⟨p4.property, QueryNormInverseRoot.safe M 128 s3 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w4 := QueryNormInverseRoot.readback M 128 s3 (by decide) w3
  have tail := run1.concat (run2.concat (run3.concat run4))
  exact ⟨s4, pin tail source, w4⟩

#axiomsClean inverse_root

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateNormalizationWords
