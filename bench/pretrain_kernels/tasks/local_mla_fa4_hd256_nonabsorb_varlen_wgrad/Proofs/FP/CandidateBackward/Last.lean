import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProduct.LastValue
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProduct.LastProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProduct.LastKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.WidenP0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.MaskP0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.ScaleP0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.ScatterV0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.TransposeK0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.ScatterK0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateActivation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateSoftmaxAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateBackward.Last

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open CandidateActivation (machine upstream values keep_wide)
open CandidateProbabilities (Data)

noncomputable section
set_option maxRecDepth 36500
set_option maxHeartbeats 3600000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev chunk (atIndex count : Nat) := (body.drop atIndex).take count

private theorem adjacent (p k n : Nat) :
    chunk p k ++ chunk (p + k) n = chunk p (k + n) := by
  simp only [chunk, ← List.drop_drop, ← List.take_add]

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (forward : Data .last s)
    (up : upstream s) (v : values s) :
    ∃ t, Trace (machine rest) limits (chunk 502 52) s t ∧
      MemoryAs t "candidate_vslice_backward" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vslice_backward_1" 262144 (fun _ => bf plus16) := by
  obtain ⟨a, matV, dv⟩ := CandidateProduct.LastValue.execute rest s forward.weights up
  obtain ⟨b, matP, dp⟩ := CandidateProduct.LastProbability.execute rest a
    (keep matV (by decide +kernel) up) (keep matV (by decide +kernel) v)
  obtain ⟨c, widen, dp32⟩ := CandidatePointwise.WidenP0.execute rest b dp
  have first := pin (matV.concat matP) (adjacent 502 4 4)
  have through := pin (first.concat widen) (adjacent 502 8 5)
  obtain ⟨d, softmax, dpSoft⟩ := CandidateSoftmaxAdjoint.execute rest .last c dp32
    (keep through (by decide +kernel) forward.probability)
  obtain ⟨e, mask, dpMask⟩ := CandidatePointwise.MaskP0.execute rest d dpSoft
  obtain ⟨f, scale, dpScaled⟩ := CandidatePointwise.ScaleP0.execute rest e dpMask
  have through := pin (through.concat softmax) (adjacent 502 13 10)
  have through := pin (through.concat mask) (adjacent 502 23 5)
  have through := pin (through.concat scale) (adjacent 502 28 5)
  obtain ⟨g, matrix, dk⟩ := CandidateProduct.LastKey.execute rest f
    (keep_wide (seg := .last) (q := Bool.true) through (by decide +kernel) forward.query) dpScaled
  have throughProduct := pin (through.concat matrix) (adjacent 502 33 4)
  have sinceValue := matP.concat (widen.concat (softmax.concat (mask.concat (scale.concat matrix))))
  obtain ⟨h, scatterV, accumulatedV⟩ := CandidatePointwise.ScatterV0.execute rest g
    (keep sinceValue (by decide +kernel) dv)
  have throughV := pin (throughProduct.concat scatterV) (adjacent 502 37 5)
  obtain ⟨j, transpose, dk16⟩ := CandidatePointwise.TransposeK0.execute rest h
    (keep scatterV (by decide +kernel) dk)
  obtain ⟨t, scatterK, kPadded⟩ := CandidatePointwise.ScatterK0.execute rest j dk16
  have throughTranspose := pin (throughV.concat transpose) (adjacent 502 42 5)
  exact ⟨t, pin (throughTranspose.concat scatterK) (adjacent 502 47 5),
    keep (transpose.concat scatterK) (by decide +kernel) accumulatedV, kPadded⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateBackward.Last
