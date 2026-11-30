import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateStateRead
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateActivation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateSetupSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateForwardSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateSuffixSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.ForwardAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.BackwardNumbers
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedWriteSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateStateRead (read_inverse)
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp scaledScore)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile literal_key_width)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared (zero_move)
open local_mla_fa4_absorb_varlen_wgrad.CandidateForward (move_score)

noncomputable section
set_option maxRecDepth 43000
set_option maxHeartbeats 850000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count
private abbrev chunk := slice body

open local_mla_fa4_absorb_reuse_varlen_dx
open local_mla_fa4_absorb_reuse_varlen_wgrad
open local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedForwardTrace (names dx)

private abbrev reused := local_mla_fa4_absorb_reuse_varlen_wgrad.Kernels.candidate.surfaceBody
private abbrev earlier := local_mla_fa4_absorb_reuse_varlen_wgrad.BufferBounds.bounds

private theorem adjacent (program : List ComputeStmt) (offset count next : Nat) :
    slice program offset count ++ slice program (offset + count) next =
      slice program offset (count + next) := by
  simp only [slice, ← List.drop_drop, ← List.take_add]

private theorem gradients_layout : slice reused 646 337 ++ slice reused 983 17 = slice reused 646 354 :=
  adjacent reused 646 337 17

private theorem tail_layout : chunk 311 326 ++ chunk 637 354 = chunk 311 680 :=
  adjacent body 311 326 354

private theorem layout : body.take 311 ++ chunk 311 680 = body := by
  change body.take 311 ++ (body.drop 311).take 680 = body
  rw [← List.take_add]
  exact List.take_of_length_le (by decide +kernel)

private abbrev backward_view (s : State Word) :=
  relabel names.symm (relabel CandidateSuffixSource.names.symm s)

private abbrev backName (r : RegionName) : RegionName :=
  CandidateSuffixSource.names.regions (names.regions r)

private theorem read_back (s : State Word) (r : RegionName) (i : Nat) :
    (relabel dx.symm (backward_view s)).mem r i = s.mem (backName (dx.regions r)) i :=
  (read_inverse dx (backward_view s) r i).trans
    ((read_inverse names (relabel CandidateSuffixSource.names.symm s) (dx.regions r) i).trans
      (read_inverse CandidateSuffixSource.names s (names.regions (dx.regions r)) i))

private theorem backward_word {s : State Word} {r actual : RegionName} {n : Nat} {value : Nat → Cell Word}
    (mapped : backName (dx.regions r) = actual) (word : MemoryAs s actual n value) :
    MemoryAs (relabel dx.symm (backward_view s)) r n value :=
  fun i hi => (read_back s r i).trans ((congrArg (fun port => s.mem port i) mapped).trans (word i hi))

private theorem backward_score {s : State Word} {r actual : RegionName} {query : Bool}
    (mapped : backName (dx.regions r) = actual)
    (word : local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords s actual query) :
    local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords (relabel dx.symm (backward_view s)) r query := by
  intro i hi
  obtain ⟨v, eq, lane⟩ := word i hi
  exact ⟨v, (read_back s r i).trans ((congrArg (fun port => s.mem port i) mapped).trans eq), lane⟩

private theorem active_view {s : State Word} (active : Active s) :
    ReusedBackwardWords.Inputs (backward_view s) ∧
      JoinedNormalizers.Joined (backward_view s) ∧ ForwardOutputCasts.InputZero (backward_view s) := by
  have output : MemoryAs (backward_view s) "candidate_vbmm_4" 131072 (fun _ => bf plus16) := by
    intro i hi
    have name : backName "candidate_vbmm_4" = "candidate_vbmm_6" := by decide +kernel
    exact (read_inverse names (relabel CandidateSuffixSource.names.symm s) "candidate_vbmm_4" i).trans
      ((read_inverse CandidateSuffixSource.names s (names.regions "candidate_vbmm_4") i).trans
        ((congrArg (fun port => s.mem port i) name).trans (active.output i hi)))
  have qPort : backName (dx.regions "candidate_vcat_7") = "candidate_vcat_9" := by decide +kernel
  have kPort : backName (dx.regions "candidate_vcat_8") = "candidate_vcat_10" := by decide +kernel
  have vPort : backName (dx.regions "candidate_vbmm_6") = "candidate_vbmm_8" := by decide +kernel
  have upstreamPort : backName (dx.regions "candidate_vmm_10") = "candidate_vmm_10" := by decide +kernel
  have logPort : backName (dx.regions "candidate_vcat_10") = "candidate_vcat_8" := by decide +kernel
  exact ⟨⟨backward_score qPort active.query, backward_score kPort active.key,
      backward_word vPort active.values, backward_word upstreamPort active.upstream⟩,
    backward_word logPort active.logs, output⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem finish (rest : Algebra Word) (s : State Word) (d : local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.Result s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (q : ZeroMemory s "candidate_vadd_5" 65536) (k : ZeroMemory s "candidate_vadd_6" 8192) :
    ∃ t, Trace (machine rest) caps (chunk 311 680) s t ∧ t.mem "out" 0 = bf plus16 := by
  let config := withLog (profile rest)
  let M := machine rest
  let back := CandidateSuffixSource.names
  let write := local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedWriteSource.names
  obtain ⟨b, steps, active⟩ := activate rest s d gradient q k
  let beforeBack := relabel back.symm b
  obtain ⟨ready, retainedLogs, retainedOutput⟩ := active_view active
  have normPort : back.regions "candidate_vto_copy_22" = "candidate_vto_copy_24" := by decide +kernel
  have keyPort : write.regions "candidate_vcat_12" = "candidate_vcat_11" := by decide +kernel
  have valuePort : write.regions "candidate_vcat_13" = "candidate_vcat_12" := by decide +kernel
  have coeffPort : write.regions "candidate_vto_copy_22" = "candidate_vto_copy_22" := by decide +kernel
  obtain ⟨c, tails, key, value, coeff⟩ := BackwardNumbers.execute config beforeBack ready retainedLogs retainedOutput
    (source_memory (names := back) normPort active.norm)
  obtain ⟨t, store, word⟩ := local_mla_fa4_absorb_varlen_wgrad.CandidateExecution.writeGradients config (relabel write.symm c)
    (source_memory (names := write) keyPort key) (source_memory (names := write) valuePort value)
    (source_memory (names := write) coeffPort coeff)
  have stores := local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedWriteSource.Slice.execute M c t store
  have endRun := pin (tails.concat stores) gradients_layout
  have actual := CandidateSuffixSource.execute M b (relabel write t) endRun
  exact ⟨relabel back (relabel write t), pin (steps.concat actual) tail_layout,
    by
      have atBack := relabel_mem back (relabel write t) "out" 0
      have atWrite := relabel_mem write t "out" 0
      have backOut : back.regions "out" = "out" := by decide +kernel
      have writeOut : write.regions "out" = "out" := by decide +kernel
      rw [backOut] at atBack
      rw [writeOut] at atWrite
      exact atBack.trans (atWrite.trans word)⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, prep, projected, q, k⟩ := CandidatePrefix.execute (withLog (profile rest)) s input
    (literal_key_width rest _)
  obtain ⟨t, endRun, word⟩ := finish rest a projected (keep prep (by decide +kernel) gradient) q k
  exact ⟨t, pin (prep.concat endRun) layout, word⟩

#axiomsClean finish
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateExecution
