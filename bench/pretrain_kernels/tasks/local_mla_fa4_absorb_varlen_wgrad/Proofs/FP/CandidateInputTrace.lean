import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateWeightsSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateOutputMove.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateHeadMove.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateRotaryMove.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceWeightCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateStem

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateInputTrace

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf tokens queryWord one16 sixteen16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent keyWeight)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricProfile (primitive backend)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_absorb_varlen_fwd
open local_mla_fa4_absorb_varlen_fwd.CandidateTrigSource (slice targetBody)
open FiniteAngleCast (FiniteMemory)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 17000000

private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.candidate.surfaceBody
private abbrev actualBounds := local_mla_fa4_absorb_varlen_fwd.WitnessInput.bounds

private theorem projection_input {s : State Word} (h : Inputs s) :
    Inputs (relabel CandidateWeightsSource.names.symm s) :=
  ⟨source_memory rfl h.wq, source_memory rfl h.gq, source_memory rfl h.projQ,
    source_memory rfl h.wk, source_memory rfl h.gk, source_memory rfl h.projK,
    source_memory rfl h.wo, source_memory rfl h.tokens⟩

private theorem trigSource :
    ProgramCorrespondence CandidateTrigSource.names (ReferencePosition.Index.code 128).surfaceBody
      (slice targetBody 80 4) := by
  prove_gradient_correspondence

private theorem trigLayout :
    slice targetBody 80 4 ++ (slice targetBody 84 25 ++ slice targetBody 109 35) =
      slice targetBody 80 64 := rfl

attribute [local irreducible] relabel local_mla_fa4_absorb_varlen_fwd.Kernels.candidate in
private theorem rotary (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) actualBounds (slice targetBody 80 64) s t ∧
      FiniteMemory t "candidate_vto_copy_14" 8192 ∧ FiniteMemory t "candidate_vto_copy_15" 8192 := by
  let M := backend rest
  let names := CandidateTrigSource.names
  let p := ReferencePosition.Index.evaluate M 128 (relabel names.symm s)
  have pos := trigSource.transfer_trace M actualBounds s p.val p.property
    (ReferencePosition.Index.safe M 128 _ (sourceBounds names actualBounds) (by decide +kernel))
  obtain ⟨a, angles, words⟩ := FullAngleFrequency.candidate rest (relabel names p.val)
  obtain ⟨t, trig, cos, sin⟩ := FullTrigonometry.execute rest (relabel names.symm a)
    (source_memory (names := names) rfl words)
  have run := CandidateTrigSource.Execute.transport M a t trig
  refine ⟨relabel names t, TraceSources.pin (pos.concat (angles.concat run)) trigLayout, ?_, ?_⟩
  · intro i live
    obtain ⟨w, cell, finite⟩ := cos i live
    exact ⟨w, (relabel_mem names t "vto_copy_14" i).trans cell, finite⟩
  · intro i live
    obtain ⟨w, cell, finite⟩ := sin i live
    exact ⟨w, (relabel_mem names t "vto_copy_15" i).trans cell, finite⟩

private theorem finite_target {p : Renaming} {s : State Word} {r dest : RegionName} {n : Nat}
    (named : p.regions r = dest) (h : FiniteMemory s r n) :
    FiniteMemory (relabel p s) dest n :=
  fun i hi => by
    obtain ⟨v, cell, finite⟩ := h i hi
    refine ⟨v, ?_, finite⟩
    rw [← named]
    exact (relabel_mem p s r i).trans cell

structure Ready (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "candidate_vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912
    (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_18" 1048576
    (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  cosine : FiniteMemory s "candidate_vto_copy_14" 8192
  sine : FiniteMemory s "candidate_vto_copy_15" 8192

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (backend rest) limits (body.take 144) s t ∧ Ready t := by
  let M := backend rest
  let wn := CandidateWeightsSource.names
  let on := CandidateOutputMove.names
  let tn := CandidateRotaryMove.names
  let kn := CandidateHeadMove.names
  obtain ⟨w, weights, staged⟩ := ReferenceWeights.execute rest (relabel wn.symm s) (projection_input inputs)
  let a := relabel wn w
  have first : Trace M limits (body.take 70) s a :=
    CandidateWeightsSource.Slice.execute M s w weights
  obtain ⟨o, output, wo⟩ := ReferenceWeightCasts.output rest (relabel on.symm a)
    (source_memory (names := on) rfl (target_memory (names := wn) rfl staged.rawOutput))
  let b := relabel on o
  have next := CandidateOutputMove.Slice.execute M a o output
  obtain ⟨q, angles, cos, sin⟩ := rotary rest (relabel tn.symm b)
  let c := relabel tn q
  have turn := CandidateRotaryMove.Slice.execute M b q angles
  have beforeHead := next.concat turn
  obtain ⟨u, head, key⟩ := ReferenceWeightCasts.key rest (relabel kn.symm c)
    (source_memory (names := kn) rfl (keep beforeHead (by decide +kernel)
      (target_memory (names := wn) rfl staged.rawKey)))
  let t := relabel kn u
  have cast := CandidateHeadMove.Slice.execute M c u head
  have at75 := concatenate_prefix (body := body) (offset := 70) (count := 5) first next
  have at139 := concatenate_prefix (body := body) (offset := 75) (count := 64) at75 turn
  have remaining := beforeHead.concat cast
  refine ⟨t, concatenate_prefix (body := body) (offset := 139) (count := 5) at139 cast,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, target_memory (names := kn) rfl key, ?_,
      finite_keep cast (by decide +kernel) (finite_target (p := tn) rfl cos),
      finite_keep cast (by decide +kernel) (finite_target (p := tn) rfl sin)⟩⟩
  · exact keep remaining (by decide +kernel) (target_memory (names := wn) rfl staged.tokens)
  · exact keep remaining (by decide +kernel) (target_memory (names := wn) rfl staged.queryWeight)
  · exact keep remaining (by decide +kernel) (target_memory (names := wn) rfl staged.queryGain)
  · exact keep remaining (by decide +kernel) (target_memory (names := wn) rfl staged.queryHeads)
  · exact keep remaining (by decide +kernel) (target_memory (names := wn) rfl staged.keyWeight)
  · exact keep remaining (by decide +kernel) (target_memory (names := wn) rfl staged.keyGain)
  · exact keep (turn.concat cast) (by decide +kernel) (target_memory (names := on) rfl wo)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateInputTrace
