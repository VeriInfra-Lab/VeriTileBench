import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateReverseCommon
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProduct.FirstValue
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProduct.FirstProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProduct.FirstKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.WidenP2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.MaskP2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.ScaleP2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateActivation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateSoftmaxAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateReverse.FirstDonor

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateActivation (machine upstream values keep_wide)
open CandidateReverseCommon (ReverseOperands)

noncomputable section
set_option maxRecDepth 36500
set_option maxHeartbeats 3600000

private abbrev body := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Kernels.candidate.surfaceBody
private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.WitnessInput.bounds
private abbrev chunk (atIndex count : Nat) := (body.drop atIndex).take count

private theorem adjacent (p k n : Nat) :
    chunk p k ++ chunk (p + k) n = chunk p (k + n) := by
  simp only [chunk, ← List.drop_drop, ← List.take_add]

attribute [local irreducible] local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (forward : ReverseOperands .first s)
    (up : upstream s) (v : values s) :
    ∃ t, Trace (machine rest) limits (chunk 616 37) s t ∧
      MemoryAs t "candidate_vbmm_14" 98304 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vbmm_16" 98304 (fun _ => fp zero32) ∧
      MemoryAs t "candidate_vmul_26" 18432 (fun _ => fp zero32) := by
  obtain ⟨a, matV, dv⟩ := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProduct.FirstValue.execute rest s forward.weights up
  obtain ⟨b, matP, dp⟩ := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProduct.FirstProbability.execute rest a
    (keep matV (by decide +kernel) up) (keep matV (by decide +kernel) v)
  obtain ⟨c, widen, dp32⟩ := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidatePointwise.WidenP2.execute rest b dp
  have first := pin (matV.concat matP) (adjacent 616 4 4)
  have through := pin (first.concat widen) (adjacent 616 8 5)
  obtain ⟨d, softmax, dpSoft⟩ := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateSoftmaxAdjoint.execute rest .first c dp32
    (keep through (by decide +kernel) forward.probability)
  obtain ⟨e, mask, dpMask⟩ := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidatePointwise.MaskP2.execute rest d dpSoft
  obtain ⟨f, scale, dpScaled⟩ := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidatePointwise.ScaleP2.execute rest e dpMask
  have through := pin (through.concat softmax) (adjacent 616 13 10)
  have through := pin (through.concat mask) (adjacent 616 23 5)
  have through := pin (through.concat scale) (adjacent 616 28 5)
  obtain ⟨g, matrix, dk⟩ := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateProduct.FirstKey.execute rest f
    (keep_wide (seg := .first) (q := Bool.true) through (by decide +kernel) forward.query) dpScaled
  have throughProduct := pin (through.concat matrix) (adjacent 616 33 4)
  have sinceValue := matP.concat (widen.concat (softmax.concat (mask.concat (scale.concat matrix))))
  exact ⟨g, throughProduct, keep sinceValue (by decide +kernel) dv, dk, keep matrix (by decide +kernel) dpScaled⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateReverse.FirstDonor
