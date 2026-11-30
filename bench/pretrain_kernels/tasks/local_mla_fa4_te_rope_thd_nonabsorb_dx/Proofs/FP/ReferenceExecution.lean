import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.ReferenceGuardSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceMaskRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceGuard
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidatePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.ReferenceHeadSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.ReferenceTailSource.Execute

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf nan16 arithmetic oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)

noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 3700000

open local_mla_fa4_absorb_varlen_dx.ReferenceTailDense (HasBf16Sums)

private abbrev shifted := Bool.false
private abbrev caps := BufferBounds.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev g := ReferenceGuardSource.names

private abbrev c := local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceGuard.cosine shifted
private abbrev d := local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceGuard.sine shifted

private theorem guard_layout :
    ((SourceLayout.referenceBody shifted).drop 80).take 47 ++
      (((SourceLayout.referenceBody shifted).drop 127).take 30 ++
        ((SourceLayout.referenceBody shifted).drop 157).take 38) =
    ReferenceGuardSource.slice ReferenceGuardSource.donor 80 115 := rfl

private theorem angle_finite (i : Nat) :
    ∃ q, (ReferenceAnglesRun.firstRow shifted i).toRat? = some q :=
  Option.isSome_iff_exists.mp
    (CandidatePosition.finite_angles shifted ⟨i % 32, Nat.mod_lt _ (by decide)⟩)

attribute [local irreducible] relabel Kernels.original in
theorem guard (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) caps ((body.drop 80).take 115) s t ∧
      MemoryAs t "vto_copy_17" 32 (fun i => bf (c i)) ∧
      MemoryAs t "vto_copy_18" 32 (fun i => bf (d i)) ∧
      MemoryAs t "vwhere" 128 (fun i => bf (VeriTile.Triton.FP.NonAbsorbWideScore.oldCausalWord i)) := by
  let M := backend rest
  obtain ⟨a, ra, table⟩ := ReferenceAnglesRun.execute rest shifted (relabel g.symm s)
  obtain ⟨b, rb, cos, sin⟩ := ReferenceTrigonometry.execute rest shifted a table
  obtain ⟨t, rt, mask⟩ := ReferenceMaskRun.execute rest shifted b
  have cosPort : g.regions "vto_copy_17" = "vto_copy_17" := by decide +kernel
  have sinPort : g.regions "vto_copy_18" = "vto_copy_18" := by decide +kernel
  have maskPort : g.regions "vwhere" = "vwhere" := by decide +kernel
  exact ⟨relabel g t, ReferenceGuardSource.execute M s t (pin (ra.concat (rb.concat rt)) guard_layout),
    target_memory (names := g) cosPort (keep rt (by decide +kernel) (fun i h => cos i (by omega))),
    target_memory (names := g) sinPort (keep rt (by decide +kernel) (fun i h => sin i (by omega))),
    target_memory (names := g) maskPort mask⟩


private abbrev h := ReferenceHeadSource.names
private abbrev n := ReferenceTailSource.names

private theorem tail_layout : ReferenceTailSource.slice ReferenceTailSource.donor 182 582 =
    ReferenceTailSource.donor.drop 182 := rfl

private theorem tail_full : ReferenceTailSource.slice ReferenceTailSource.target 195 582 = body.drop 195 := rfl

private theorem donor_steps : ReferenceTailSource.slice ReferenceTailSource.donor 182 274 ++
    ReferenceTailSource.donor.drop 456 = ReferenceTailSource.donor.drop 182 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem project (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) caps (body.take 80) s t ∧ Prepared "" t := by
  have initial : Inputs (relabel h.symm s) :=
    ⟨source_memory (names := h) (by decide +kernel) input.input,
      source_memory (names := h) (by decide +kernel) input.queryProjection,
      source_memory (names := h) (by decide +kernel) input.queryGain,
      source_memory (names := h) (by decide +kernel) input.queryHeads,
      source_memory (names := h) (by decide +kernel) input.keyProjection,
      source_memory (names := h) (by decide +kernel) input.keyGain,
      source_memory (names := h) (by decide +kernel) input.keyHeads,
      source_memory (names := h) (by decide +kernel) input.outputWeight⟩
  obtain ⟨a, old, data⟩ := local_mla_fa4_nonabsorb_varlen_dx.ReferencePrefix.project rest (relabel h.symm s) initial
  exact ⟨relabel h a, ReferenceHeadSource.execute (backend rest) s a old,
    ⟨target_memory (names := h) (by decide +kernel) data.input,
      target_memory (names := h) (by decide +kernel) data.queryProjection,
      target_memory (names := h) (by decide +kernel) data.queryGain,
      target_memory (names := h) (by decide +kernel) data.queryHeads,
      target_memory (names := h) (by decide +kernel) data.keyProjection,
      target_memory (names := h) (by decide +kernel) data.keyGain,
      target_memory (names := h) (by decide +kernel) data.keyHeads,
      target_memory (names := h) (by decide +kernel) data.outputWeight⟩⟩

attribute [local irreducible] Kernels.original relabel in
theorem tail (rest : Algebra Word) (s : State Word) (ready : Prepared "" s)
    (cosine sine : Nat → FP.Value .bf16)
    (cosines : MemoryAs s "vto_copy_17" 32 (fun i => bf (cosine i)))
    (sines : MemoryAs s "vto_copy_18" 32 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 32, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 32, ∃ sign magnitude, (sine i).decode = .finite sign magnitude)
    (mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i)))
    (sums : HasBf16Sums (arithmetic (primitive rest))) :
    ∃ t, Trace (backend rest) caps (body.drop 195) s t ∧ t.mem "out" 0 = bf nan16 := by
  have mapped : Prepared "" (relabel n.symm s) :=
    ⟨source_memory (names := n) (by decide +kernel) ready.input,
      source_memory (names := n) (by decide +kernel) ready.queryProjection,
      source_memory (names := n) (by decide +kernel) ready.queryGain,
      source_memory (names := n) (by decide +kernel) ready.queryHeads,
      source_memory (names := n) (by decide +kernel) ready.keyProjection,
      source_memory (names := n) (by decide +kernel) ready.keyGain,
      source_memory (names := n) (by decide +kernel) ready.keyHeads,
      source_memory (names := n) (by decide +kernel) ready.outputWeight⟩
  obtain ⟨a, forward, heads⟩ := local_mla_fa4_nonabsorb_varlen_dx.ReferencePrefix.after_guard rest (relabel n.symm s) mapped
    cosine sine (source_memory (names := n) (by decide +kernel) cosines)
    (source_memory (names := n) (by decide +kernel) sines) cosFinite sinFinite
    (source_memory (names := n) (by decide +kernel) mask)
  obtain ⟨t, backward, word⟩ := local_mla_fa4_nonabsorb_varlen_dx.ReferenceExecution.after_adjoint rest a sums heads
  have through := pin (forward.concat backward) (donor_steps.trans tail_layout.symm)
  have read := relabel_mem n t "out" 0
  rw [show n.regions "out" = "out" by decide +kernel] at read
  exact ⟨relabel n t, pin (ReferenceTailSource.execute (backend rest) s t through) tail_full, read.trans word⟩


attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sums : HasBf16Sums (arithmetic (primitive rest))) :
    ∃ t, Trace (backend rest) caps body s t ∧ t.mem "out" 0 = bf nan16 := by
  obtain ⟨a, beginRun, inputData⟩ := project rest s input
  obtain ⟨b, guardRun, cos, sin, mask⟩ := guard rest a
  have ready : Prepared "" b :=
    ⟨keep guardRun (by decide +kernel) inputData.input, keep guardRun (by decide +kernel) inputData.queryProjection,
      keep guardRun (by decide +kernel) inputData.queryGain, keep guardRun (by decide +kernel) inputData.queryHeads,
      keep guardRun (by decide +kernel) inputData.keyProjection, keep guardRun (by decide +kernel) inputData.keyGain,
      keep guardRun (by decide +kernel) inputData.keyHeads, keep guardRun (by decide +kernel) inputData.outputWeight⟩
  obtain ⟨t, remaining, result⟩ := tail rest b ready c d cos sin
    (fun i _ => TrigonometricProfile.cosine_finite (angle_finite i).choose_spec)
    (fun i _ => TrigonometricProfile.sine_finite (angle_finite i).choose_spec) mask sums
  have prefixRun := concatenate_prefix (body := body) (offset := 80) (count := 115) beginRun guardRun
  exact ⟨t, concatenate_tail (body := body) (offset := 195) prefixRun remaining, result⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.ReferenceExecution
