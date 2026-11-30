import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradientTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.DenseAdjointRun

open VeriTile Triton FP.Structural
open local_mla_fa4_absorb_varlen_dx
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open FullCandidateRotation (finite_keep)
open AdjointModel (machine)

noncomputable section
set_option maxRecDepth 43000
set_option maxHeartbeats 29000000

private abbrev limits := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
private abbrev body := local_mla_fa4_absorb_varlen_dx.Kernels.candidate.surfaceBody
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private theorem stitch {A : Algebra Word} {s a t : State Word} (offset first last : Nat)
    (beginning : Trace A limits (slice offset first) s a)
    (ending : Trace A limits (slice (offset + first) last) a t) :
    Trace A limits (slice offset (first + last)) s t := by
  apply pin (beginning.concat ending)
  simp only [slice, ← List.drop_drop, ← List.take_add]

private theorem signed_zero {s : State Word} {r : RegionName} {n : Nat}
    (data : MemoryAs s r n (fun _ => bf plus16)) : ZeroMemory s r n :=
  fun i live => ⟨Bool.false, data i live⟩

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (keyWords : CandidateGradientJoin.Key.Joined s)
    (valueWords : CandidateGradientJoin.Value.Joined s)
    (keys : AdjointMatrix.HeadKeys.Coefficients s) :
    ∃ t, Trace (machine rest) limits (slice 941 19) s t ∧
      MemoryAs t "candidate_vsum_4" 8192 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vadd_18" 65536 (fun _ => bf plus16) := by
  obtain ⟨s947, step941, words941⟩ := RotaryAdjoint.Stage941.execute_zero rest s
    keyWords
  have run947 := step941
  obtain ⟨s951, step947, words947⟩ := AdjointMatrix.HeadKeys.execute rest s947
    (signed_zero (keep (run947) (by decide +kernel) keyWords))
    (keep (run947) (by decide +kernel) keys)
  have run951 := stitch 941 6 4 run947 step947
  obtain ⟨s955, step951, words951⟩ := AdjointMatrix.HeadValues.execute rest s951
    (signed_zero (keep (run951) (by decide +kernel) valueWords))
    (keep (run951) (by decide +kernel) keys)
  have run955 := stitch 941 10 4 run951 step951
  obtain ⟨s960, step955, words955⟩ := RotaryAdjoint.Stage955.execute rest s955
    (keep (step951) (by decide +kernel) words947)
    (words951)
  have run960 := stitch 941 14 5 run955 step955
  exact ⟨s960, run960, keep (step947.concat (step951.concat step955)) (by decide +kernel) words941, words955⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.DenseAdjointRun
