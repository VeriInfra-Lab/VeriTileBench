import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProduct.MiddleValue
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProduct.MiddleProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProduct.MiddleKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.WidenP1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.MaskP1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.ScaleP1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.ScatterV1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.TransposeK1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.ScatterK1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.AddV1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.AddK1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateActivation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateSoftmaxAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateBackward.Middle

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
theorem execute (rest : Algebra Word) (s : State Word) (forward : Data .middle s)
    (up : upstream s) (v : values s)
    (previousV : MemoryAs s "candidate_vslice_backward" 262144 (fun _ => bf plus16))
    (previousK : MemoryAs s "candidate_vslice_backward_1" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (chunk 554 62) s t ∧
      MemoryAs t "candidate_vadd_9" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vadd_10" 262144 (fun _ => bf plus16) := by
  obtain ⟨a, matV, dv⟩ := CandidateProduct.MiddleValue.execute rest s forward.weights up
  obtain ⟨b, matP, dp⟩ := CandidateProduct.MiddleProbability.execute rest a
    (keep matV (by decide +kernel) up) (keep matV (by decide +kernel) v)
  obtain ⟨c, widen, dp32⟩ := CandidatePointwise.WidenP1.execute rest b dp
  have first := pin (matV.concat matP) (adjacent 554 4 4)
  have through := pin (first.concat widen) (adjacent 554 8 5)
  obtain ⟨d, softmax, dpSoft⟩ := CandidateSoftmaxAdjoint.execute rest .middle c dp32
    (keep through (by decide +kernel) forward.probability)
  obtain ⟨e, mask, dpMask⟩ := CandidatePointwise.MaskP1.execute rest d dpSoft
  obtain ⟨f, scale, dpScaled⟩ := CandidatePointwise.ScaleP1.execute rest e dpMask
  have through := pin (through.concat softmax) (adjacent 554 13 10)
  have through := pin (through.concat mask) (adjacent 554 23 5)
  have through := pin (through.concat scale) (adjacent 554 28 5)
  obtain ⟨g, matrix, dk⟩ := CandidateProduct.MiddleKey.execute rest f
    (keep_wide (seg := .middle) (q := Bool.true) through (by decide +kernel) forward.query) dpScaled
  have throughProduct := pin (through.concat matrix) (adjacent 554 33 4)
  have sinceValue := matP.concat (widen.concat (softmax.concat (mask.concat (scale.concat matrix))))
  obtain ⟨h, scatterV, accumulatedV⟩ := CandidatePointwise.ScatterV1.execute rest g
    (keep sinceValue (by decide +kernel) dv)
  have throughV := pin (throughProduct.concat scatterV) (adjacent 554 37 5)
  obtain ⟨j, addV, vJoined⟩ := CandidatePointwise.AddV1.execute rest h
    (keep throughV (by decide +kernel) previousV) accumulatedV
  have throughJoin := pin (throughV.concat addV) (adjacent 554 42 5)
  obtain ⟨k, transpose, dk16⟩ := CandidatePointwise.TransposeK1.execute rest j
    (keep (scatterV.concat addV) (by decide +kernel) dk)
  obtain ⟨l, scatterK, kPadded⟩ := CandidatePointwise.ScatterK1.execute rest k dk16
  have throughTranspose := pin (throughJoin.concat transpose) (adjacent 554 47 5)
  have throughScatter := pin (throughTranspose.concat scatterK) (adjacent 554 52 5)
  obtain ⟨t, addK, kJoined⟩ := CandidatePointwise.AddK1.execute rest l
    (keep throughScatter (by decide +kernel) previousK) kPadded
  exact ⟨t, pin (throughScatter.concat addK) (adjacent 554 57 5),
    keep (transpose.concat (scatterK.concat addK)) (by decide +kernel) vJoined, kJoined⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateBackward.Middle
