import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateStateRead
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.BackwardNumbers
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateForwardSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateBackwardSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateAdjointSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateWriteback
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateActivation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateStateRead (read_inverse)
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile literal_key_width)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared (zero_move)
open local_mla_fa4_absorb_varlen_wgrad.CandidateForward (move_score)

noncomputable section
set_option maxRecDepth 45000
set_option maxHeartbeats 900000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev slice (c : List ComputeStmt) (start count : Nat) := (c.drop start).take count
private abbrev chunk := slice body

open local_mla_fa4_te_rope_thd_absorb_dx.CandidateSetup (Projected Saved keep_saved rename_finite)
open local_mla_fa4_te_rope_thd_absorb_dx.RotaryCoefficients (FiniteCoefficients)
open local_mla_fa4_te_rope_thd_absorb_dx.RotaryAdjointRun (keep_coefficients)
open local_mla_fa4_absorb_reuse_varlen_dx
open local_mla_fa4_absorb_varlen_dx.CandidateGradientJoin (Joined)

private abbrev forwardNames := CandidateForwardSource.names
private abbrev backwardNames := CandidateBackwardSource.names
private abbrev adjointNames := CandidateAdjointSource.names

private theorem layout : body.take 311 ++ chunk 311 984 = body := by
  change body.take 311 ++ (body.drop 311).take 984 = body
  rw [← List.take_add]
  exact List.take_of_length_le (by decide +kernel)

private theorem projection_at {s : State Word} (data : Projected s) :
    local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.Result (relabel forwardNames.symm s) := by
  have qPort : forwardNames.regions "candidate_vmm_1" = "candidate_vmm_1" := by decide +kernel
  have latentPort : forwardNames.regions "candidate_vmm_2" = "candidate_vmm_2" := by decide +kernel
  have normPort : forwardNames.regions "candidate_vto_copy_24" = "candidate_vto_copy_23" := by decide +kernel
  have headPort : forwardNames.regions "candidate_vto_copy_20" = "candidate_vto_copy_5" := by decide +kernel
  have weightPort : forwardNames.regions "candidate_vto_copy_6" = "candidate_vto_copy_6" := by decide +kernel
  exact ⟨source_memory qPort data.query, source_memory latentPort data.latent,
    source_memory normPort data.normalized, source_memory headPort data.keyHeads,
    source_memory weightPort data.outputWeight⟩

private abbrev donorNames := local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource.names

private abbrev backward_view (s : State Word) := relabel backwardNames.symm (relabel forwardNames s)

private abbrev active_name (r : RegionName) : RegionName :=
  forwardNames.regions.symm (backwardNames.regions r)

private theorem read_forward (p : Renaming) (s : State Word) (r : RegionName) (i : Nat) :
    (relabel p s).mem r i = s.mem (p.regions.symm r) i :=
  (congrArg (fun port => (relabel p s).mem port i) (p.regions.apply_symm_apply r)).symm.trans
    (relabel_mem p s (p.regions.symm r) i)

private theorem read_active (s : State Word) (r : RegionName) (i : Nat) :
    (relabel donorNames.symm (backward_view s)).mem r i = s.mem (active_name (donorNames.regions r)) i :=
  (read_inverse donorNames (backward_view s) r i).trans
    ((read_inverse backwardNames (relabel forwardNames s) (donorNames.regions r) i).trans
      (read_forward forwardNames s (backwardNames.regions (donorNames.regions r)) i))

private theorem active_word {s : State Word} {source target : RegionName} {n : Nat}
    {value : Nat → Cell Word} (mapped : active_name (donorNames.regions source) = target)
    (data : MemoryAs s target n value) :
    MemoryAs (relabel donorNames.symm (backward_view s)) source n value :=
  fun i hi => (read_active s source i).trans ((congrArg (fun port => s.mem port i) mapped).trans (data i hi))

private theorem active_score {s : State Word} {source target : RegionName} {query : Bool}
    (mapped : active_name (donorNames.regions source) = target)
    (data : local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords s target query) :
    local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords
      (relabel donorNames.symm (backward_view s)) source query := by
  intro i hi
  obtain ⟨word, read, lane⟩ := data i hi
  exact ⟨word, (read_active s source i).trans ((congrArg (fun port => s.mem port i) mapped).trans read), lane⟩

private theorem backward_at {s : State Word}
    (data : local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateExecution.Active s) :
    ReusedBackwardSegment.Inputs (backward_view s) ∧
      JoinedNormalizers.Joined (backward_view s) ∧ ForwardOutputCasts.InputZero (backward_view s) := by
  have output : ForwardOutputCasts.InputZero (backward_view s) := by
    intro i hi
    have renamed : active_name "candidate_vbmm_4" = "candidate_vbmm_6" := by decide +kernel
    exact (read_inverse backwardNames (relabel forwardNames s) "candidate_vbmm_4" i).trans
      ((read_forward forwardNames s (backwardNames.regions "candidate_vbmm_4") i).trans
        ((congrArg (fun port => s.mem port i) renamed).trans (data.output i hi)))
  have qPort : active_name (donorNames.regions "candidate_vcat_7") = "candidate_vcat_9" := by decide +kernel
  have kPort : active_name (donorNames.regions "candidate_vcat_8") = "candidate_vcat_10" := by decide +kernel
  have vPort : active_name (donorNames.regions "candidate_vbmm_6") = "candidate_vbmm_8" := by decide +kernel
  have upstreamPort : active_name (donorNames.regions "candidate_vmm_10") = "candidate_vmm_10" := by decide +kernel
  have logPort : active_name (donorNames.regions "candidate_vcat_10") = "candidate_vcat_8" := by decide +kernel
  exact ⟨⟨active_score qPort data.query, active_score kPort data.key,
      active_word vPort data.values, active_word upstreamPort data.upstream⟩,
    active_word logPort data.logs, output⟩

private theorem saved_at {s : State Word} (data : Saved s) : Saved (relabel adjointNames.symm s) :=
  ⟨source_memory rfl data.queryInput, source_memory rfl data.queryNorm, source_memory rfl data.keyInput,
    source_memory rfl data.keyNorm, source_memory rfl data.queryGain, source_memory rfl data.keyGain,
    source_memory rfl data.queryWeight, source_memory rfl data.queryHeads, source_memory rfl data.keyWeight⟩

private theorem joined_word {s : State Word} {source target : RegionName} {n : Nat}
    (mapped : backwardNames.regions.symm (adjointNames.regions target) = donorNames.regions source)
    (data : MemoryAs (relabel donorNames.symm s) source n (fun _ => bf plus16)) :
    MemoryAs (relabel adjointNames.symm (relabel backwardNames s)) target n (fun _ => bf plus16) := by
  intro i hi
  exact (read_inverse adjointNames (relabel backwardNames s) target i).trans
    ((read_forward backwardNames s (adjointNames.regions target) i).trans
      ((congrArg (fun port => s.mem port i) mapped).trans
        ((read_inverse donorNames s source i).symm.trans (data i hi))))

private theorem gradients_at {s : State Word} (data : BackwardNumbers.Joined s)
    (keyHeads : local_mla_fa4_absorb_varlen_dx.AdjointMatrix.HeadKeys.Coefficients (relabel backwardNames s))
    (saved : Saved (relabel backwardNames s)) (coefficients : FiniteCoefficients (relabel backwardNames s)) :
    local_mla_fa4_te_rope_thd_absorb_dx.CandidateExecution.AdjointInputs (relabel adjointNames.symm (relabel backwardNames s)) := by
  have queryPort : backwardNames.regions.symm (adjointNames.regions "candidate_vcat_12") =
      donorNames.regions "candidate_vcat_11" := by decide +kernel
  have keyPort : backwardNames.regions.symm (adjointNames.regions "candidate_vcat_13") =
      donorNames.regions "candidate_vcat_12" := by decide +kernel
  have valuePort : backwardNames.regions.symm (adjointNames.regions "candidate_vcat_14") =
      donorNames.regions "candidate_vcat_13" := by decide +kernel
  have headPort : adjointNames.regions "candidate_vto_copy_5" = "candidate_vto_copy_5" := by decide +kernel
  have qCos : adjointNames.symm.regions "candidate_vto_copy_24" = "candidate_vto_copy_24" := by decide +kernel
  have qSin : adjointNames.symm.regions "candidate_vto_copy_25" = "candidate_vto_copy_25" := by decide +kernel
  have kCos : adjointNames.symm.regions "candidate_vto_copy_26" = "candidate_vto_copy_26" := by decide +kernel
  have kSin : adjointNames.symm.regions "candidate_vto_copy_27" = "candidate_vto_copy_27" := by decide +kernel
  exact ⟨joined_word queryPort data.query, joined_word keyPort data.key,
    joined_word valuePort data.value, source_memory headPort keyHeads, saved_at saved,
    ⟨rename_finite (n := adjointNames.symm) qCos coefficients.queryCos,
      rename_finite (n := adjointNames.symm) qSin coefficients.querySin,
      rename_finite (n := adjointNames.symm) kCos coefficients.keyCos,
      rename_finite (n := adjointNames.symm) kSin coefficients.keySin⟩⟩

private theorem tail_layout : chunk 311 326 ++ (chunk 637 384 ++ chunk 1021 274) = chunk 311 984 := by
  have late : chunk 637 384 ++ chunk 1021 274 = chunk 637 658 := by
    simpa only [chunk, slice, ← List.drop_drop] using
      (List.take_add (l := body.drop 637) (i := 384) (j := 274)).symm
  rw [late]
  simpa only [chunk, slice, ← List.drop_drop] using
    (List.take_add (l := body.drop 311) (i := 326) (j := 658)).symm

attribute [local irreducible] Kernels.candidate relabel in
theorem finish (rest : Algebra Word) (s : State Word) (data : Projected s) (saved : Saved s)
    (coefficients : FiniteCoefficients s) (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (q : ZeroMemory s "candidate_vadd_5" 65536) (k : ZeroMemory s "candidate_vadd_6" 8192) :
    ∃ t, Trace (machine rest) caps (chunk 311 984) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := machine rest
  let config := withLog (profile rest)
  have upstreamPort : forwardNames.regions "input1" = "input1" := by decide +kernel
  have queryPort : forwardNames.symm.regions "candidate_vadd_5" = "candidate_vadd_5" := by decide +kernel
  have keyPort : forwardNames.symm.regions "candidate_vadd_6" = "candidate_vadd_6" := by decide +kernel
  obtain ⟨a, forward, active⟩ := local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateExecution.activate rest (relabel forwardNames.symm s)
    (projection_at data) (source_memory (names := forwardNames) upstreamPort gradient)
    (zero_move (p := forwardNames.symm) queryPort q) (zero_move (p := forwardNames.symm) keyPort k)
  let a' := relabel forwardNames a
  have first := CandidateForwardSource.execute M s a forward
  obtain ⟨inputs, logs, out⟩ := backward_at active
  obtain ⟨b, backward, joined⟩ := BackwardNumbers.execute config (relabel backwardNames.symm a') inputs logs out
  let b' := relabel backwardNames b
  have second := CandidateBackwardSource.execute M a' b backward
  have through := first.concat second
  have kept := keep_coefficients through coefficients (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨t, writes, word⟩ := local_mla_fa4_te_rope_thd_absorb_dx.CandidateExecution.from_adjoints rest (relabel adjointNames.symm b')
    (gradients_at joined (keep through (by decide +kernel) data.keyHeads)
      (keep_saved through saved (by decide +kernel)) kept)
  have third := CandidateAdjointSource.execute M b' t writes
  exact ⟨relabel adjointNames t, pin (first.concat (second.concat third)) tail_layout,
    by
      have read := relabel_mem adjointNames t "out" 0
      have outPort : adjointNames.regions "out" = "out" := by decide +kernel
      rw [outPort] at read
      exact read.trans word⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, prep, data, saved, q, k, coefficients⟩ := CandidatePrefix.execute (withLog (profile rest)) s input
    (literal_key_width rest _)
  obtain ⟨t, later, word⟩ := finish rest a data saved coefficients (keep prep (by decide +kernel) gradient) q k
  exact ⟨t, pin (prep.concat later) layout, word⟩

#axiomsClean finish
#axiomsClean execute
end

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.CandidateExecution
