import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.Preparation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateSetupSource.Initial
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateSetupSource.Output
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateSetupSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateMiddleSource.Middle
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MiddleCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateProjection

open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp headLane headLane32 newCausalWord one16 initialLatent keyWord
   candidate_chunk2_ports candidate_chunk3_ports candidate_chunk4_ports
   candidateScoreHeadsPorts candidateFirstScorePorts)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_nonabsorb_sink_fwd
open ProjectionPrefix (Inputs Projected)
open RenamedMemory (source_memory target_memory)
open WitnessFrames (covered concatenate_prefix)
open MiddleSource (candidate2Names candidate3Names candidate4Names)
open ScoreSource (scoreHeadsNames firstScoreNames)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 14000000

private abbrev prep := local_mla_fa4_nonabsorb_wgrad.CandidateSetupSource.names
private abbrev names := local_mla_fa4_nonabsorb_wgrad.CandidateMiddleSource.names
private abbrev bounds := local_mla_fa4_nonabsorb_wgrad.CandidateMiddleSource.former
private abbrev limits := local_mla_fa4_nonabsorb_wgrad.CandidateMiddleSource.limits
private abbrev body := local_mla_fa4_nonabsorb_wgrad.CandidateMiddleSource.targetBody
private abbrev donor := local_mla_fa4_nonabsorb_wgrad.CandidateMiddleSource.donorBody
private abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count

private theorem initial_layout :
    slice body 0 70 ++ (slice body 70 5 ++ slice body 75 5) = body.take 80 := rfl

private theorem initial_trace (M : Algebra Word) (s t : State Word)
    (ran : Trace M bounds Preparation.candidateCode (relabel prep.symm s) t) :
    Trace M limits (body.take 80) s (relabel prep t) := by
  open local_mla_fa4_nonabsorb_wgrad.CandidateSetupSource in
    rw [← initial_layout]
    exact transfer M _ _ s t
      (join Initial.correspondence (join Output.correspondence Key.correspondence))
      (append (Initial.bounded M) (append (Output.bounded M) (Key.bounded M))) ran

private theorem normalize_input {s : State Word} (input : Inputs s) : Inputs (relabel prep.symm s) :=
  ⟨source_memory (names := prep) (by decide +kernel) input.tokens,
   source_memory (names := prep) (by decide +kernel) input.queryProjection,
   source_memory (names := prep) (by decide +kernel) input.queryGamma,
   source_memory (names := prep) (by decide +kernel) input.queryHeads,
   source_memory (names := prep) (by decide +kernel) input.keyProjection,
   source_memory (names := prep) (by decide +kernel) input.keyGamma,
   source_memory (names := prep) (by decide +kernel) input.keyHeads,
   source_memory (names := prep) (by decide +kernel) input.outputWeights,
   source_memory (names := prep) (by decide +kernel) input.sink⟩

private theorem projected_port {s : State Word} {r : RegionName} {n : Nat} {w : Nat → Cell Word}
    (same : names.regions r = prep.regions r) (word : MemoryAs s r n w) :
    MemoryAs (relabel names.symm (relabel prep s)) r n w :=
  source_memory (names := names) same (target_memory (names := prep) rfl word)

private theorem prepared {s : State Word} (input : Projected "candidate_" s) :
    Projected "candidate_" (relabel names.symm (relabel prep s)) :=
  ⟨projected_port (by decide +kernel) input.tokens,
   projected_port (by decide +kernel) input.queryProjection,
   projected_port (by decide +kernel) input.queryGamma,
   projected_port (by decide +kernel) input.queryHeads,
   projected_port (by decide +kernel) input.keyProjection,
   projected_port (by decide +kernel) input.keyGamma,
   projected_port (by decide +kernel) input.keyHeads,
   projected_port (by decide +kernel) input.outputWeights⟩

private theorem capacities2 :
    ∀ r n, (r,n) ∈ candidate_chunk2_ports → n ≤ sourceBounds candidate2Names bounds r :=
  covered (by decide +kernel)

private theorem capacities3 :
    ∀ r n, (r,n) ∈ candidate_chunk3_ports → n ≤ sourceBounds candidate3Names bounds r :=
  covered (by decide +kernel)


private theorem projection_binding :
    slice donor 90 57 ++ slice donor 147 49 = slice donor 90 106 := rfl

private theorem correspondence_take {a b : List ComputeStmt}
    (n : Nat) (h : ProgramCorrespondence names a b) :
    ProgramCorrespondence names (a.take n) (b.take n) := by
  induction h generalizing n with
  | empty => simp only [List.take_nil]; exact .empty
  | cons stmt _ ih =>
    cases n with
    | zero => exact .empty
    | succ n => exact .cons stmt (ih n)

private theorem arguments : ProgramCorrespondence names (slice donor 90 106) (slice body 80 106) := by
  have exactAll := CandidateMiddleSource.Middle.correspondence
  -- This slice ends before the donor's synthetic rotary and attention stages.
  simpa only [CandidateMiddleSource.slice, slice, List.take_take, show min 106 230 = (106 : Nat) from rfl] using correspondence_take 106 exactAll

private theorem fits (M : Algebra Word) :
    VeriTile.Triton.FP.AbsorbCandidateBounds.Transfers M bounds (sourceBounds names limits) (slice donor 90 106) := by
  intro stmt occurs s safe
  have subset : (slice donor 90 106) <+: (slice donor 90 230) := by
    have h := List.take_prefix 106 ((donor.drop 90).take 230)
    simpa only [slice, List.take_take, show min 106 230 = (106 : Nat) from rfl] using h
  exact CandidateMiddleSource.Middle.bounded M stmt (subset.subset occurs) s safe

structure Result (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  key : MemoryAs s "candidate_vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256))))
  normalizedKey : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => bf one16)
  keyHeads : MemoryAs s "candidate_vto_copy_16" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (Models.candidateBackend rest) limits (body.take 186) s t ∧ Result t := by
  let configured := local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.configured (Models.candidateDonor rest)
  let cfg := projectionRest (literalRest configured)
  let M := model configured
  obtain ⟨p, prelude, projected⟩ :=
    Preparation.candidate configured (relabel prep.symm s) (normalize_input inputs)
  let a := relabel prep p
  have atA := initial_trace M s p prelude
  have ready := prepared projected
  obtain ⟨b, ⟨ranB, queryB, keyB, gammaB, headsB, weightsB, tokens⟩, _⟩ :=
    MiddleCandidate.run_candidate2 cfg bounds (relabel names.symm a) capacities2
      ready.queryProjection ready.queryGamma ready.queryHeads
      ready.keyProjection ready.keyGamma ready.keyHeads ready.outputWeights ready.tokens
  obtain ⟨c, ⟨ranC, query, latent, normal, heads, weights⟩, _⟩ :=
    MiddleCandidate.run_candidate3 cfg bounds b capacities3 queryB keyB gammaB headsB weightsB tokens
  have moved := CandidateMiddleSource.transfer M _ _ a c arguments (fits M) (pin (ranB.concat ranC) projection_binding)
  have ran := concatenate_prefix (body := body) (offset := 80) (count := 106) atA moved
  change Trace (local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.backend (Models.candidateDonor rest))
    limits (body.take 186) s (relabel names c) at ran
  rw [Models.candidate_donor rest] at ran
  exact ⟨relabel names c, ran, ⟨target_memory (names := names) (by decide +kernel) query,
    target_memory (names := names) (by decide +kernel) latent,
    target_memory (names := names) (by decide +kernel) normal,
    target_memory (names := names) (by decide +kernel) heads,
    target_memory (names := names) (by decide +kernel) weights⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateProjection
