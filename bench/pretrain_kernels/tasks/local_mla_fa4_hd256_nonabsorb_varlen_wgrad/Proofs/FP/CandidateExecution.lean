import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateBackward.Last
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateBackward.Middle
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateBackward.First
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateWeightDots
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.PlaceValue
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.PlaceKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.AddWeight
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePointwise.Store

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open CandidateActivation (machine coefficients keep_phase)

noncomputable section
set_option maxRecDepth 38500
set_option maxHeartbeats 4700000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev slice (start count : Nat) := (body.drop start).take count

private theorem write_layout :
    slice 678 4 ++ (slice 682 4 ++ (slice 686 5 ++ (slice 691 5 ++ (slice 696 5 ++ slice 701 4)))) = body.drop 678 := rfl

attribute [local irreducible] Kernels.candidate in
private theorem finish (rest : Algebra Word) (s : State Word) (coeff : coefficients s)
    (values : MemoryAs s "candidate_vadd_11" 262144 (fun _ => bf plus16))
    (keys : MemoryAs s "candidate_vadd_12" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps (body.drop 678) s t ∧ t.mem "out" 0 = bf plus16 := by
  let config := primitive (withBf16Add rest)
  obtain ⟨a, rv, dwv⟩ := CandidateWeightDots.execute config .value s coeff values
  obtain ⟨b, rk, dwk⟩ := CandidateWeightDots.execute config .key a
    (keep rv (by decide +kernel) coeff) (keep rv (by decide +kernel) keys)
  obtain ⟨c, pv, v⟩ := CandidatePointwise.PlaceValue.execute rest b (keep rk (by decide +kernel) dwv)
  obtain ⟨d, pk, k⟩ := CandidatePointwise.PlaceKey.execute rest c (keep pv (by decide +kernel) dwk)
  obtain ⟨e, add, known⟩ := CandidatePointwise.AddWeight.execute rest d (keep pk (by decide +kernel) v) k
  obtain ⟨t, out, final⟩ := CandidatePointwise.Store.execute rest e known
  exact ⟨t, pin (rv.concat (rk.concat (pv.concat (pk.concat (add.concat out))))) write_layout,
    final 0 (by decide)⟩

private theorem tail_layout :
    slice 502 52 ++ (slice 554 62 ++ (slice 616 62 ++ body.drop 678)) = body.drop 502 := rfl

private theorem packed_layout :
    slice 338 164 ++ body.drop 502 = body.drop 338 := rfl

attribute [local irreducible] Kernels.candidate in
theorem after_active (rest : Algebra Word) (a : State Word) (data : CandidateActivation.Active a) :
    ∃ t, Trace (machine rest) caps (body.drop 502) a t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨b, last, v0, k0⟩ := CandidateBackward.Last.execute rest a data.last data.gradient data.baseValues
  obtain ⟨c, middle, v1, k1⟩ := CandidateBackward.Middle.execute rest b
    (keep_phase last (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) data.middle)
    (keep last (by decide +kernel) data.gradient) (keep last (by decide +kernel) data.baseValues) v0 k0
  have late := last.concat middle
  obtain ⟨d, first, v2, k2⟩ := CandidateBackward.First.execute rest c
    (keep_phase late (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) data.first)
    (keep late (by decide +kernel) data.gradient) (keep late (by decide +kernel) data.baseValues) v1 k1
  have allHeads := last.concat (middle.concat first)
  obtain ⟨t, tail, result⟩ := finish rest d (keep allHeads (by decide +kernel) data.norm) v2 k2
  exact ⟨t, pin (last.concat (middle.concat (first.concat tail))) tail_layout, result⟩

#axiomsClean finish
#axiomsClean after_active
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateExecution
