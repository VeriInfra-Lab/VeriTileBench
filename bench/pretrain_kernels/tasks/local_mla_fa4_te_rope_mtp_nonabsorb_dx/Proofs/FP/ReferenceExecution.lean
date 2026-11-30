import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_nonabsorb_dx.Proofs.FP.ReferenceGuardSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceMaskRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceGuard
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidatePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_dx.ReferenceExecution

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

private abbrev shifted := Bool.true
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


private theorem equal_bounds : local_mla_fa4_te_rope_thd_nonabsorb_dx.BufferBounds.bounds = caps := rfl
private theorem equal_prefix : local_mla_fa4_te_rope_thd_nonabsorb_dx.Kernels.original.surfaceBody.take 80 = body.take 80 := rfl
private theorem equal_suffix : local_mla_fa4_te_rope_thd_nonabsorb_dx.Kernels.original.surfaceBody.drop 195 = body.drop 195 := rfl

attribute [local irreducible] Kernels.original local_mla_fa4_te_rope_thd_nonabsorb_dx.Kernels.original in
theorem project (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) caps (body.take 80) s t ∧ Prepared "" t := by
  rw [← equal_prefix, ← equal_bounds]
  exact local_mla_fa4_te_rope_thd_nonabsorb_dx.ReferenceExecution.project rest s input

attribute [local irreducible] Kernels.original local_mla_fa4_te_rope_thd_nonabsorb_dx.Kernels.original in
theorem tail (rest : Algebra Word) (s : State Word) (ready : Prepared "" s)
    (cosine sine : Nat → FP.Value .bf16)
    (cosines : MemoryAs s "vto_copy_17" 32 (fun i => bf (cosine i)))
    (sines : MemoryAs s "vto_copy_18" 32 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 32, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 32, ∃ sign magnitude, (sine i).decode = .finite sign magnitude)
    (mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i)))
    (sums : HasBf16Sums (arithmetic (primitive rest))) :
    ∃ t, Trace (backend rest) caps (body.drop 195) s t ∧ t.mem "out" 0 = bf nan16 := by
  rw [← equal_suffix, ← equal_bounds]
  exact local_mla_fa4_te_rope_thd_nonabsorb_dx.ReferenceExecution.tail rest s ready cosine sine cosines sines cosFinite sinFinite mask sums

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_dx.ReferenceExecution
