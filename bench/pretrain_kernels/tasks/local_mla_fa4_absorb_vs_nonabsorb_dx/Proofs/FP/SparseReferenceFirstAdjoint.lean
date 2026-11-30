import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceAttentionExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceDerivatives

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceFirstAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open SparseQueryComputation (backend)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 10000000

private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev slice (off count : Nat) := (body.drop off).take count
private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (data : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (data i hi)

structure Ready (s : State Word) : Prop where
  attention : SparseReferenceAttentionExecution.Ready s
  delta : MemoryAs s "vmul_21" 131072 (fun _ => fp zero32)
  key : MemoryAs s "vbmm_8" 196608 (fun _ => fp zero32)
  value : MemoryAs s "vbmm_6" 131072 (fun _ => bf plus16)

theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (backend rest) limits (body.take 423) s t ∧ Ready t := by
  let M := witnessRest (withKeyWidth rest)
  obtain ⟨a, front, saved⟩ := SparseReferenceAttentionExecution.original rest s input dy
  obtain ⟨b, vRun, value⟩ := SparseOverflowReferenceDots.execute M .later a saved.secondWeight saved.gradient
  have vZero : MemoryAs b "vbmm_6" 131072 (fun _ => bf plus16) := fun i hi => value i hi
  obtain ⟨c, score, dp⟩ := SparseOverflowReferenceScores.execute M .later b
    (keep vRun (by decide +kernel) saved.gradient) (keep vRun (by decide +kernel) saved.values)
  have before := vRun.concat score
  obtain ⟨t, deriv, ds, dk⟩ := SparseReferenceDerivatives.execute rest .later c dp
    (keep before (by decide +kernel) saved.secondProb) (keep before (by decide +kernel) saved.secondQuery)
  have tail := before.concat deriv
  have prefixV := concatenate_prefix (body := body) (offset := 386) (count := 4) front vRun
  have prefixP := concatenate_prefix (body := body) (offset := 390) (count := 4) prefixV score
  exact ⟨t, concatenate_prefix (body := body) (offset := 394) (count := 29) prefixP deriv,
    ⟨⟨⟨keep tail (by decide +kernel) saved.heads.query, keep tail (by decide +kernel) saved.heads.key⟩,
      keep tail (by decide +kernel) saved.firstQuery, keep tail (by decide +kernel) saved.secondQuery,
      keep tail (by decide +kernel) saved.firstProb, keep tail (by decide +kernel) saved.secondProb,
      keep tail (by decide +kernel) saved.firstWeight, keep tail (by decide +kernel) saved.secondWeight,
      keep tail (by decide +kernel) saved.values, keep tail (by decide +kernel) saved.gradient,
      keep tail (by decide +kernel) saved.latent⟩, ds, dk, keep (score.concat deriv) (by decide +kernel) vZero⟩⟩

#axiomsClean original
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceFirstAdjoint
