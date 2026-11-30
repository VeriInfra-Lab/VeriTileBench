import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateProjected
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAngleRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotarySeed

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 22000000

private abbrev surface := Kernels.candidate.surfaceBody
private abbrev angles := (surface.drop 186).take 25

private theorem contiguous :
    surface.take 186 ++ angles = surface.take 211 := by
  simpa only [angles] using (List.take_add (l := surface) (i := 186) (j := 25)).symm

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {n : Nat} {word : Nat → Cell Word} (ran : Trace M bounds angles s t)
    (readonly : angles.all (avoids r) = Bool.true) (src : MemoryAs s r n word) :
    MemoryAs t r n word := by
  intro i hi
  exact (preserved M r i angles readonly s t ran.ran).trans (src i hi)

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (ProjectionRun.backend (withKeyWidth rest)) bounds (surface.take 211) s t ∧
      CandidateProjected.Result t ∧
      CandidateAngles.OriginLanes t "candidate_vmul_18" (fun _ => zero32) := by
  obtain ⟨s₁, projection, data⟩ := CandidateProjected.execute rest s input
  obtain ⟨t, angleRun, origin⟩ := CandidateAngleRun.execute (withKeyWidth rest) s₁
  refine ⟨t, Eq.mp (congrArg (fun code =>
    Trace (ProjectionRun.backend (withKeyWidth rest)) bounds code s t) contiguous)
    (projection.concat angleRun), ?_, origin⟩
  exact ⟨keep angleRun (by decide +kernel) data.query,
    keep angleRun (by decide +kernel) data.latent,
    keep angleRun (by decide +kernel) data.normalized,
    keep angleRun (by decide +kernel) data.keyHeads,
    keep angleRun (by decide +kernel) data.outputWeight⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotarySeed
