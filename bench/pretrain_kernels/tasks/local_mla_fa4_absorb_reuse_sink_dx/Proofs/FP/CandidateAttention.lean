import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueProductZero
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateValueAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidatePostAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateGradient

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Inputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Preparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Rotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Weights1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Scores2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Weights2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Readout

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateAttention

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness (keyWeight)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames
  (concatenate_prefix concatenate_tail)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)

open local_mla_fa4_absorb_reuse_sink_dsink
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Triton.FP.Structural.RegisterRenaming

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 23000000

private abbrev limits := ReferenceTransport.bounds
private abbrev surface := local_mla_fa4_absorb_reuse_sink_dsink.Kernels.candidate.surfaceBody
private abbrev slice (start count : Nat) := (surface.drop start).take count
private abbrev configured := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogWord.withLog

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive (withBf16Sums (configured rest))

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (known : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i live => (preserved M r i code frame s t ran.ran).trans (known i live)

private theorem checked {code : List ComputeStmt} {ports : List RegionName}
    (h : ports.all (fun r => code.all (avoids r)) = Bool.true)
    {r : RegionName} (here : r ∈ ports) : code.all (avoids r) = Bool.true :=
  List.all_eq_true.mp h r here

private theorem joined_frames :
    (["candidate_vlogsumexp", "candidate_vlogsumexp_1"] : List RegionName).all
      (fun r => (slice 478 5).all (avoids r)) = Bool.true := by decide +kernel

private theorem before_adjoint : slice 478 5 ++ slice 483 5 = slice 478 10 := rfl

private theorem saved_key_heads : (slice 478 10).all (avoids "candidate_vto_copy_5") = Bool.true := by
  decide +kernel

private theorem saved_joined_values : (slice 483 5).all (avoids "candidate_vcat_4") = Bool.true := by
  decide +kernel

private theorem before_projection : slice 478 10 ++ slice 488 4 = slice 478 14 := rfl


private abbrev names := CandidatePrefixSource.names
private abbrev actual := CandidatePrefixSource.targetBody
private abbrev bounded := CandidatePrefixSource.limits
private abbrev original := CandidatePrefixSource.donorBody
private abbrev cut (p : List ComputeStmt) (offset width : Nat) := (p.drop offset).take width

abbrev HeadOutput (s : State Word) := MemoryAs s "candidate_vbmm_3" 262144 (fun _ => bf plus16)
abbrev LogSumExp (s : State Word) := MemoryAs s "candidate_vcat_5" 2048 (fun i => lseCell (i / 8))

attribute [local irreducible] local_mla_fa4_absorb_reuse_sink_dsink.Kernels.candidate in
private theorem numeric (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) limits (surface.take 492) s t ∧
      HeadOutput t ∧ LogSumExp t ∧ CandidateScoreExecution.Ready t := by
  obtain ⟨a, stem, ready, scores⟩ := CandidateScoreExecution.first rest s inputs sink
  obtain ⟨b, looked, readouts⟩ := local_mla_fa4_absorb_reuse_sink_dsink.CandidateAttention.execute rest a ready scores
  obtain ⟨c, pack, data⟩ := CandidateValueJoin.execute (primitive rest) b readouts.firstValues readouts.secondValues
  obtain ⟨d, log, lse⟩ := CandidatePostAttention.normalizers (primitive rest) c
    (keep pack (checked joined_frames (by decide)) readouts.firstLSE)
    (keep pack (checked joined_frames (by decide)) readouts.secondLSE)
  have readout := pin (pack.concat log) before_adjoint
  have keys := keep looked (by decide +kernel) ready.keyHeads
  obtain ⟨t, adjoint, output⟩ := CandidateValueAdjoint.execute (primitive rest) d CandidateValueJoin.word
    (fun i _ => CandidateValueProductZero.zero_product (CandidateValueJoin.row i))
    (keep log saved_joined_values data) (keep readout saved_key_heads keys)
  have ran := pin (readout.concat adjoint) before_projection
  have forward := concatenate_prefix (body := surface) (offset := 329) (count := 149) stem looked
  have tail := looked.concat ran
  exact ⟨t, concatenate_prefix (body := surface) (offset := 478) (count := 14) forward ran,
    output, keep adjoint (by decide +kernel) lse,
    ⟨keep tail (by decide +kernel) ready.query, keep tail (by decide +kernel) ready.key,
      keep tail (by decide +kernel) ready.absorbed, keep tail (by decide +kernel) ready.latent,
      keep tail (by decide +kernel) ready.keyHeads, keep tail (by decide +kernel) ready.outputWeights,
      keep tail (by decide +kernel) ready.sink⟩⟩

private theorem source_inputs {s : State Word} (p : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) p.wq,
    source_memory (names := names) (by decide +kernel) p.gq,
    source_memory (names := names) (by decide +kernel) p.projQ,
    source_memory (names := names) (by decide +kernel) p.wk,
    source_memory (names := names) (by decide +kernel) p.gk,
    source_memory (names := names) (by decide +kernel) p.projK,
    source_memory (names := names) (by decide +kernel) p.wo,
    source_memory (names := names) (by decide +kernel) p.tokens⟩

private theorem layout (p : List ComputeStmt) :
    (cut p 0 80 ++ (cut p 80 106 ++ (cut p 186 80 ++ (cut p 266 63 ++ (cut p 329 45 ++ (cut p 374 59 ++ (cut p 433 45 ++ cut p 478 14))))))) = p.take 492 := by
  unfold cut
  simp only [List.drop_zero]
  rw [← List.drop_drop (i := 45) (j := 433), ← List.take_add, ← List.drop_drop (i := 59) (j := 374), ← List.take_add, ← List.drop_drop (i := 45) (j := 329), ← List.take_add, ← List.drop_drop (i := 63) (j := 266), ← List.take_add, ← List.drop_drop (i := 80) (j := 186), ← List.take_add, ← List.drop_drop (i := 106) (j := 80), ← List.take_add, ← List.take_add]

attribute [local irreducible] local_mla_fa4_absorb_reuse_sink_dx.Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) bounded (actual.take 492) s t ∧
      HeadOutput t ∧ LogSumExp t ∧ CandidateScoreExecution.Ready (relabel names.symm t) := by
  let M := backend rest
  obtain ⟨t, ran, heads, lse, data⟩ := numeric rest (relabel names.symm s) (source_inputs inputs)
    (source_memory (names := names) (by decide +kernel) sink)
  open CandidatePrefixSource in
  have proof : ProgramCorrespondence names (original.take 492) (actual.take 492) := by
    rw [← layout original, ← layout actual]
    exact (join CandidatePrefixSource.Inputs.correspondence (join CandidatePrefixSource.Preparation.correspondence (join CandidatePrefixSource.Rotation.correspondence (join CandidatePrefixSource.Scores.correspondence (join CandidatePrefixSource.Weights1.correspondence (join CandidatePrefixSource.Scores2.correspondence (join CandidatePrefixSource.Weights2.correspondence CandidatePrefixSource.Readout.correspondence)))))))
  have caps : Transfers M limits (sourceBounds names bounded) (original.take 492) := by
    rw [← layout original]
    exact (append (CandidatePrefixSource.Inputs.bounded M) (append (CandidatePrefixSource.Preparation.bounded M) (append (CandidatePrefixSource.Rotation.bounded M) (append (CandidatePrefixSource.Scores.bounded M) (append (CandidatePrefixSource.Weights1.bounded M) (append (CandidatePrefixSource.Scores2.bounded M) (append (CandidatePrefixSource.Weights2.bounded M) (CandidatePrefixSource.Readout.bounded M))))))))
  have back : relabel names.symm (relabel names t) = t := relabel_inverse names.symm t
  exact ⟨relabel names t, transfer M _ _ s t proof caps ran,
    target_memory (names := names) (by decide +kernel) heads,
    target_memory (names := names) (by decide +kernel) lse, back.symm ▸ data⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateAttention
