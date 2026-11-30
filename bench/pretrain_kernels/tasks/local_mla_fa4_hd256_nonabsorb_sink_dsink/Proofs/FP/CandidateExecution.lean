import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16)
open VeriTile.Triton.FP.NonAbsorbWideScore (witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 23000000

private abbrev limits := WitnessInput.bounds
private abbrev surface := Kernels.candidate.surfaceBody
private abbrev slice (offset count : Nat) := (surface.drop offset).take count

private theorem keep {M : Algebra Word} {body : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word} (ran : Trace M limits body s t)
    (frame : body.all (avoids r) = Bool.true) (cells : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (cells i live)

private theorem checked {body : List ComputeStmt} {ports : List RegionName}
    (check : ports.all (fun r => body.all (avoids r)) = Bool.true)
    {r : RegionName} (used : r ∈ ports) : body.all (avoids r) = Bool.true :=
  List.all_eq_true.mp check r used

private theorem upstream_frame : (surface.take 398).all (avoids "input1") = Bool.true := by
  decide +kernel

private theorem projection_frames :
    (["candidate_vsoftmax", "candidate_vsoftmax_1", "candidate_vbmm_1"] : List RegionName).all
      (fun r => (slice 398 8).all (avoids r)) = Bool.true := by decide +kernel

private theorem later_frames :
    (["candidate_vsoftmax", "candidate_vmm_4", "candidate_vbmm_1"] : List RegionName).all
      (fun r => (slice 406 35).all (avoids r)) = Bool.true := by decide +kernel

private theorem earlier_frame : (slice 441 35).all (avoids "candidate_vto_copy_32") = Bool.true := by
  decide +kernel

private structure Ready (s : State Word) : Prop where
  later : MemoryAs s "candidate_vsoftmax_1" 132096 probabilityCell
  earlier : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell
  values : Zero16 s "candidate_vbmm_1" 524288
  upstream : Zero16 s "candidate_vmm_4" 524288

attribute [local irreducible] Kernels.candidate in
private theorem through_projection (rest : Algebra Word) (s : State Word) (inputs : Input s)
    (upstream : Zero16 s "input1" 131072) :
    ∃ t, Trace (model rest) limits (surface.take 406) s t ∧ Ready t := by
  obtain ⟨a, scoreRun, ready⟩ := CandidateScoreExecution.execute rest s inputs
  obtain ⟨b, attentionRun, attention⟩ := CandidateAttention.execute rest a ready
  have throughAttention := concatenate_prefix (body := surface) scoreRun attentionRun
  obtain ⟨t, projectionRun, gradient⟩ := CandidateGradientProjection.execute (projectionRest (witnessRest (literalRest rest))) b
    (keep throughAttention upstream_frame upstream) attention.outputWeights
  exact ⟨t, concatenate_prefix (body := surface) throughAttention projectionRun,
    ⟨keep projectionRun (checked projection_frames (by decide)) attention.secondProbability,
     keep projectionRun (checked projection_frames (by decide)) attention.firstProbability,
     keep projectionRun (checked projection_frames (by decide)) attention.valueProjection, gradient⟩⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Input s)
    (upstream : Zero16 s "input1" 131072) :
    ∃ t, Trace (model rest) limits surface s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, initial, ready⟩ := through_projection rest s inputs upstream
  obtain ⟨b, laterRun, later⟩ := CandidateGradient.execute rest .later a ready.upstream ready.values ready.later
  obtain ⟨c, earlierRun, earlier⟩ := CandidateGradient.execute rest .earlier b
    (keep laterRun (checked later_frames (by decide)) ready.upstream)
    (keep laterRun (checked later_frames (by decide)) ready.values)
    (keep laterRun (checked later_frames (by decide)) ready.earlier)
  obtain ⟨t, storeRun, observed⟩ := CandidateOutput.execute rest c
    (keep earlierRun earlier_frame later) earlier
  have throughLater := concatenate_prefix (body := surface) initial laterRun
  have throughEarlier := concatenate_prefix (body := surface) throughLater earlierRun
  exact ⟨t, concatenate_tail (body := surface) throughEarlier storeRun, observed⟩

#axiomsClean through_projection
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateExecution
