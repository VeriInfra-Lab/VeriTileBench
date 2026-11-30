import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateWeightDots
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScatterValueEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.AddValue
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.NarrowKeyEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScatterKeyEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.AddKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.PlaceValue
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.PlaceKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.AddWeight
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.Store

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateWeightFinish

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateBackward (program limits slice configured arithmetic backend keep)

noncomputable section
set_option maxRecDepth 25500
set_option maxHeartbeats 11500000

private theorem joined_layout :
    slice 515 5 ++ (slice 520 5 ++ (slice 525 5 ++ (slice 530 5 ++ slice 535 5))) = slice 515 25 := rfl

private theorem projected_layout :
    slice 540 4 ++ (slice 544 4 ++ (slice 548 5 ++ slice 553 5)) = slice 540 18 := rfl

private theorem stored_layout :
    slice 515 25 ++ (slice 540 18 ++ (slice 558 5 ++ slice 563 4)) = program.drop 515 := rfl

private structure Joined (s : State Word) : Prop where
  value : MemoryAs s "candidate_vadd_8" 524288 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vadd_9" 524288 (fun _ => bf plus16)
  normalizedKey : MemoryAs s "candidate_vto_copy_22" 65536 (fun _ => bf one16)

attribute [local irreducible] Kernels.candidate in
private theorem join_heads (rest : Algebra Word) (s : State Word) (ready : CandidateBackward.Both s) :
    ∃ t, Trace (backend rest) limits (slice 515 25) s t ∧ Joined t := by
  let cfg := configured rest
  obtain ⟨a, vEarly, valueEarly⟩ := CandidatePointwise.ScatterValueEarlier.execute cfg s ready.earlierValues
  obtain ⟨b, vJoin, values⟩ := CandidatePointwise.AddValue.execute rest a
    (keep vEarly (by decide +kernel) ready.laterValues) valueEarly
  obtain ⟨c, kCast, cast⟩ := CandidatePointwise.NarrowKeyEarlier.execute cfg b
    (keep (vEarly.concat vJoin) (by decide +kernel) ready.earlierKeys)
  obtain ⟨d, kEarly, keyEarly⟩ := CandidatePointwise.ScatterKeyEarlier.execute cfg c cast
  obtain ⟨t, kJoin, keys⟩ := CandidatePointwise.AddKey.execute rest d
    (keep (vEarly.concat (vJoin.concat (kCast.concat kEarly))) (by decide +kernel) ready.laterKeys) keyEarly
  have ran := pin (vEarly.concat (vJoin.concat (kCast.concat (kEarly.concat kJoin)))) joined_layout
  exact ⟨t, ran, ⟨keep (kCast.concat (kEarly.concat kJoin)) (by decide +kernel) values,
    keys, keep ran (by decide +kernel) ready.normalizedKey⟩⟩

attribute [local irreducible] Kernels.candidate in
private theorem finish (rest : Algebra Word) (s : State Word) (ready : CandidateBackward.Both s) :
    ∃ t, Trace (backend rest) limits (program.drop 515) s t ∧ t.mem "out" 0 = bf plus16 := by
  let base := configured rest
  let cfg := arithmetic rest
  obtain ⟨a, joinRun, joined⟩ := join_heads rest s ready
  obtain ⟨b, vDot, values⟩ := CandidateWeightDots.execute cfg .value a joined.normalizedKey joined.value
  have vRun : Trace (backend rest) limits (slice 540 4) a b := vDot
  obtain ⟨c, kDot, keys⟩ := CandidateWeightDots.execute cfg .key b
    (keep vRun (by decide +kernel) joined.normalizedKey)
    (keep vRun (by decide +kernel) joined.key)
  have kRun : Trace (backend rest) limits (slice 544 4) b c := kDot
  obtain ⟨d, vPlace, valueWeights⟩ := CandidatePointwise.PlaceValue.execute base c
    (keep kRun (by decide +kernel) values)
  obtain ⟨e, kPlace, keyWeights⟩ := CandidatePointwise.PlaceKey.execute base d
    (keep vPlace (by decide +kernel) keys)
  obtain ⟨f, weightAdd, combined⟩ := CandidatePointwise.AddWeight.execute rest e
    (keep kPlace (by decide +kernel) valueWeights) keyWeights
  obtain ⟨t, write, found⟩ := CandidatePointwise.Store.execute base f combined
  have projected := pin (vRun.concat (kRun.concat (vPlace.concat kPlace))) projected_layout
  exact ⟨t, pin (joinRun.concat (projected.concat (weightAdd.concat write))) stored_layout,
    found 0 (by decide)⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Input s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits program s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, forward, ready⟩ := CandidateProbabilities.execute (configured rest) s input gradient
  obtain ⟨b, later, saved⟩ := CandidateBackward.later rest a ready
  obtain ⟨c, earlier, gradients⟩ := CandidateBackward.earlier rest b saved
  obtain ⟨t, stored, found⟩ := finish rest c gradients
  have throughLater := concatenate_prefix (body := program) (offset := 416) (count := 57) forward later
  have throughEarlier := concatenate_prefix (body := program) (offset := 473) (count := 42) throughLater earlier
  exact ⟨t, concatenate_tail (body := program) (offset := 515) throughEarlier stored, found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateWeightFinish
