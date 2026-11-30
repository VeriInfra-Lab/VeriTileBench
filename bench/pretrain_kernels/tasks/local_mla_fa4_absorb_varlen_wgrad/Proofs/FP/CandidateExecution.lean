import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateWeightTileWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateWeightPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateGradientOutputStore
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile literal_key_width)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

private theorem write_layout :
    chunk 894 4 ++ (chunk 898 4 ++ (chunk 902 5 ++ chunk 907 4)) = chunk 894 17 := rfl

attribute [local irreducible] Kernels.candidate in
theorem writeGradients (rest : Algebra Word) (s : State Word)
    (keys : CandidateGradientJoin.Key.Joined s) (values : CandidateGradientJoin.Value.Joined s)
    (coeff : CandidateForward.Coefficients s) :
    ∃ t, Trace (backend rest) caps (chunk 894 17) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, keyDot, key⟩ := CandidateWeightTileWords.execute rest .key s keys coeff
  obtain ⟨b, valueDot, value⟩ := CandidateWeightTileWords.execute rest .value a
    (keep keyDot (by decide +kernel) values) (keep keyDot (by decide +kernel) coeff)
  obtain ⟨c, pack, output⟩ := CandidateWeightPack.execute rest b
    (keep valueDot (by decide +kernel) key) value
  obtain ⟨t, write, first⟩ := CandidateGradientOutputStore.execute (backend rest) c plus16 (output 0 (by decide))
  exact ⟨t, pin (keyDot.concat (valueDot.concat (pack.concat write))) write_layout, first⟩

private theorem layout : body.take 894 ++ chunk 894 17 = body := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  let p := profile rest
  let f := withLog p
  obtain ⟨a, front, ready, normalized⟩ := CandidateForward.execute p s input gradient (literal_key_width rest _)
  obtain ⟨b, back, keys, values, coeff⟩ := CandidateBackward.execute f a ready normalized
  obtain ⟨t, write, first⟩ := writeGradients f b keys values coeff
  have before := concatenate_prefix (body := body) (offset := 557) (count := 337) front back
  exact ⟨t, pin (before.concat write) layout, first⟩

#axiomsClean writeGradients
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateExecution
