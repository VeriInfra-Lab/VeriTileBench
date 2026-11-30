import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateInputSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateOutputCastSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateKeyCastSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateProjectionSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceWeightCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateProjectedRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent keyWeight)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricProfile (backend primitive)
open TraceSources (pin)
open local_mla_fa4_absorb_varlen_wgrad
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 21000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

structure Result (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  latent : MemoryAs s "candidate_vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512))))
  normalized : MemoryAs s "candidate_vto_copy_24" 65536 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_20" 1048576
    (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

private theorem layout :
    chunk 0 70 ++ (chunk 70 5 ++ (chunk 75 5 ++ chunk 80 106)) = body.take 186 := rfl

private theorem projection_layout :
    ProjectionCorrespondence.candidate Bool.false =
      CandidateProjectionSource.slice CandidateProjectionSource.donor 80 106 := rfl

private theorem atSource {s : State Word} (input : Inputs s) :
    Inputs (relabel CandidateInputSource.names.symm s) :=
  ⟨source_memory rfl input.wq, source_memory rfl input.gq, source_memory rfl input.projQ,
    source_memory rfl input.wk, source_memory rfl input.gk, source_memory rfl input.projK,
    source_memory rfl input.wo, source_memory rfl input.tokens⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits (body.take 186) s t ∧ Result t := by
  let M := backend rest
  let w := CandidateInputSource.names
  let o := CandidateOutputCastSource.names
  let k := CandidateKeyCastSource.names
  let n := CandidateProjectionSource.names
  obtain ⟨a, weights, packed⟩ := ReferenceWeights.execute rest (relabel w.symm s) (atSource input)
  let a' := relabel w a
  have first := CandidateInputSource.Slice.execute M s a weights
  obtain ⟨b, outCast, output⟩ := ReferenceWeightCasts.output rest (relabel o.symm a')
    (source_memory (names := o) rfl (target_memory (names := w) rfl packed.rawOutput))
  let b' := relabel o b
  have second := CandidateOutputCastSource.Slice.execute M a' b outCast
  obtain ⟨c, keyCast, key⟩ := ReferenceWeightCasts.key rest (relabel k.symm b')
    (source_memory (names := k) rfl (keep second (by decide +kernel) (target_memory (names := w) rfl packed.rawKey)))
  let c' := relabel k c
  have third := CandidateKeyCastSource.Slice.execute M b' c keyCast
  have casts := second.concat third
  have ready : Prepared "candidate_" (relabel n.symm c') := ⟨
    source_memory (names := n) rfl (keep casts (by decide +kernel) (target_memory (names := w) rfl packed.tokens)),
    source_memory (names := n) rfl (keep casts (by decide +kernel) (target_memory (names := w) rfl packed.queryWeight)),
    source_memory (names := n) rfl (keep casts (by decide +kernel) (target_memory (names := w) rfl packed.queryGain)),
    source_memory (names := n) rfl (keep casts (by decide +kernel) (target_memory (names := w) rfl packed.queryHeads)),
    source_memory (names := n) rfl (keep casts (by decide +kernel) (target_memory (names := w) rfl packed.keyWeight)),
    source_memory (names := n) rfl (keep casts (by decide +kernel) (target_memory (names := w) rfl packed.keyGain)),
    source_memory (names := n) rfl (target_memory (names := k) rfl key),
    source_memory (names := n) rfl (keep third (by decide +kernel) (target_memory (names := o) rfl output))⟩
  obtain ⟨t, projected, data⟩ := ProjectedRun.candidate (primitive rest) Bool.false
    (relabel n.symm c') divisor ready
  have last := CandidateProjectionSource.Slice.execute M c' t (pin projected projection_layout)
  exact ⟨relabel n t, pin (first.concat (second.concat (third.concat last))) layout, ⟨
    target_memory (names := n) rfl data.query, target_memory (names := n) rfl data.latent,
    target_memory (names := n) rfl data.normalized, target_memory (names := n) rfl data.keyHeads,
    target_memory (names := n) rfl data.outputWeight⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection
