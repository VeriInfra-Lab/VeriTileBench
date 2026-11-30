import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateSetup
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateSetupSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateForwardSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.ForwardAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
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
set_option maxHeartbeats 2000000

private abbrev dx := local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource.names

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count
private abbrev chunk := slice body

open local_mla_fa4_absorb_reuse_varlen_dx


private theorem adjacent (program : List ComputeStmt) (offset count next : Nat) :
    slice program offset count ++ slice program (offset + count) next =
      slice program offset (count + next) := by
  simp only [slice, ← List.drop_drop, ← List.take_add]

private theorem source_coefficients {s : State Word} (d : local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.Result s)
    (q : ZeroMemory s "candidate_vadd_5" 65536) (k : ZeroMemory s "candidate_vadd_6" 8192) :
    ForwardAttention.Inputs (relabel CandidateForwardSource.names.symm s) := by
  let n := CandidateForwardSource.names
  have queryPort : n.regions "candidate_vmm_1" = "candidate_vmm_1" := by decide +kernel
  have headPort : n.regions "candidate_vto_copy_5" = "candidate_vto_copy_20" := by decide +kernel
  have normalizedPort : n.regions "candidate_vto_copy_21" = "candidate_vto_copy_24" := by decide +kernel
  have queryRotary : n.symm.regions "candidate_vadd_5" = "candidate_vcat_4" := by decide +kernel
  have keyRotary : n.symm.regions "candidate_vadd_6" = "candidate_vcat_5" := by decide +kernel
  exact ⟨source_memory (names := n) queryPort d.query, source_memory (names := n) headPort d.keyHeads,
    source_memory (names := n) normalizedPort d.normalized,
    zero_move (p := n.symm) queryRotary q, zero_move (p := n.symm) keyRotary k⟩

structure Active (s : State Word) : Prop where
  query : local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords s "candidate_vcat_9" Bool.true
  key : local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords s "candidate_vcat_10" Bool.false
  values : MemoryAs s "candidate_vbmm_8" 131072 (fun _ => bf plus16)
  upstream : MemoryAs s "candidate_vmm_10" 131072 (fun _ => bf plus16)
  logs : MemoryAs s "candidate_vcat_8" 1024 (fun _ => fp scaledScore)
  output : MemoryAs s "candidate_vbmm_6" 131072 (fun _ => bf plus16)
  norm : MemoryAs s "candidate_vto_copy_24" 65536
    (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)

private theorem observed_forward {s : State Word} (log : JoinedNormalizers.Joined s)
    (out : ForwardOutputCasts.InputZero s) :
    MemoryAs (relabel CandidateForwardSource.names s) "candidate_vcat_8" 1024 (fun _ => fp scaledScore) ∧
      MemoryAs (relabel CandidateForwardSource.names s) "candidate_vbmm_6" 131072 (fun _ => bf plus16) := by
  let f := CandidateForwardSource.names
  have logPort : dx.regions "candidate_vcat_10" = "candidate_vcat_7" := by decide +kernel
  have actualLog : MemoryAs s "candidate_vcat_7" 1024 (fun _ => fp scaledScore) :=
    relabel_inverse dx s ▸ target_memory (names := dx) logPort log
  exact ⟨target_memory (names := f) (by decide +kernel) actualLog,
    target_memory (names := f) (by decide +kernel) out⟩


private abbrev Projected := local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.Result

private structure ForwardReady (s : State Word) : Prop where
  projected : Projected s
  gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)
  queryZeros : ZeroMemory s "candidate_vadd_5" 65536
  keyZeros : ZeroMemory s "candidate_vadd_6" 8192
  logs : MemoryAs s "candidate_vcat_8" 1024 (fun _ => fp scaledScore)
  output : MemoryAs s "candidate_vbmm_6" 131072 (fun _ => bf plus16)

#axiomsClean observed_forward

attribute [local irreducible] Kernels.candidate in
private theorem forward_attention (rest : Algebra Word) (s : State Word) (data : Projected s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (q : ZeroMemory s "candidate_vadd_5" 65536) (k : ZeroMemory s "candidate_vadd_6" 8192) :
    ∃ t, Trace (machine rest) caps (chunk 311 300) s t ∧ ForwardReady t := by
  let f := CandidateForwardSource.names
  let M := machine rest
  obtain ⟨a, front, logs, output⟩ := ForwardAttention.execute (profile rest) (relabel f.symm s)
    (source_coefficients data q k)
  let t := relabel f a
  have ran : Trace M caps (chunk 311 300) s t := CandidateForwardSource.execute M s a front
  obtain ⟨lse, value⟩ := observed_forward logs output
  have projected : Projected t := ⟨keep ran (by decide +kernel) data.query,
    keep ran (by decide +kernel) data.latent, keep ran (by decide +kernel) data.normalized,
    keep ran (by decide +kernel) data.keyHeads, keep ran (by decide +kernel) data.outputWeight⟩
  exact ⟨t, ran, ⟨projected, keep ran (by decide +kernel) gradient,
    zero_keep ran (by decide +kernel) q, zero_keep ran (by decide +kernel) k, lse, value⟩⟩

#axiomsClean forward_attention

private theorem setup_view {s : State Word} (d : Projected s) :
    Projected (relabel CandidateSetupSource.names.symm s) := by
  let setup := CandidateSetupSource.names
  exact ⟨source_memory (names := setup) rfl d.query, source_memory (names := setup) rfl d.latent,
    source_memory (names := setup) rfl d.normalized, source_memory (names := setup) rfl d.keyHeads,
    source_memory (names := setup) rfl d.outputWeight⟩

attribute [local irreducible] Kernels.candidate in
private theorem prepare_backward (rest : Algebra Word) (s : State Word) (data : ForwardReady s) :
    ∃ t, Trace (machine rest) caps (chunk 611 26) s t ∧ Active t := by
  let config := withLog (profile rest)
  let setup := CandidateSetupSource.names
  obtain ⟨b, pre, packs⟩ := local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateSetup.finish config
    (relabel setup.symm s) (setup_view data.projected)
    (source_memory (names := setup) rfl data.gradient)
    (zero_move (p := setup.symm) rfl data.queryZeros)
    (zero_move (p := setup.symm) rfl data.keyZeros)
  have prepared := CandidateSetupSource.Slice.execute (machine rest) s b pre
  exact ⟨relabel setup b, prepared, ⟨
    move_score (p := setup) rfl packs.query, move_score (p := setup) rfl packs.key,
    target_memory (names := setup) rfl packs.value, target_memory (names := setup) rfl packs.upstream,
    keep prepared (by decide +kernel) data.logs, keep prepared (by decide +kernel) data.output,
    keep prepared (by decide +kernel) data.projected.normalized⟩⟩

#axiomsClean prepare_backward

attribute [local irreducible] Kernels.candidate in
theorem activate (rest : Algebra Word) (s : State Word) (d : Projected s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (q : ZeroMemory s "candidate_vadd_5" 65536) (k : ZeroMemory s "candidate_vadd_6" 8192) :
    ∃ t, Trace (machine rest) caps (chunk 311 326) s t ∧ Active t := by
  obtain ⟨a, pre, data⟩ := forward_attention rest s d gradient q k
  obtain ⟨t, post, ready⟩ := prepare_backward rest a data
  exact ⟨t, pin (pre.concat post) (adjacent body 311 300 26), ready⟩

#axiomsClean activate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateExecution
