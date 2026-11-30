import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.ReferenceProjectionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.ReferenceGuardSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.ReferenceTailSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceGuard
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidatePosition

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)

noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 3700000

private abbrev shifted := Bool.false
private abbrev caps := BufferBounds.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev v := ReferenceProjectionSource.names
private abbrev g := ReferenceGuardSource.names
private abbrev n := ReferenceTailSource.names
private abbrev c := local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceGuard.cosine shifted
private abbrev d := local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceGuard.sine shifted

private theorem guard_layout :
    ((SourceLayout.referenceBody shifted).drop 80).take 47 ++
      (((SourceLayout.referenceBody shifted).drop 127).take 30 ++
        ((SourceLayout.referenceBody shifted).drop 157).take 38) =
    ReferenceGuardSource.slice ReferenceGuardSource.donor 80 115 := rfl

private theorem tail_layout : ReferenceTailSource.slice ReferenceTailSource.donor 177 296 =
    ReferenceTailSource.donor.drop 177 := rfl

private theorem full_tail : ReferenceTailSource.slice ReferenceTailSource.target 190 296 = body.drop 190 := rfl

private theorem angle_finite (i : Nat) :
    ∃ q, (ReferenceAnglesRun.firstRow shifted i).toRat? = some q :=
  Option.isSome_iff_exists.mp
    (CandidatePosition.finite_angles shifted ⟨i % 32, Nat.mod_lt _ (by decide)⟩)

attribute [local irreducible] relabel Kernels.original in
private theorem guard (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) caps ((body.drop 75).take 115) s t ∧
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

private theorem input_at {s : State Word} (input : Inputs s) : Inputs (relabel v.symm s) :=
  ⟨source_memory (names := v) (by decide +kernel) input.input,
    source_memory (names := v) (by decide +kernel) input.queryProjection,
    source_memory (names := v) (by decide +kernel) input.queryGain,
    source_memory (names := v) (by decide +kernel) input.queryHeads,
    source_memory (names := v) (by decide +kernel) input.keyProjection,
    source_memory (names := v) (by decide +kernel) input.keyGain,
    source_memory (names := v) (by decide +kernel) input.keyHeads,
    source_memory (names := v) (by decide +kernel) input.outputWeight⟩

private theorem moved {M : Algebra Word} {s t : State Word} {prog : List ComputeStmt}
    {r : RegionName} {count : Nat} {word : Nat → Cell Word}
    (ran : Trace M caps prog (relabel v s) t)
    (vp : v.regions r = r) (np : n.regions r = r)
    (unchanged : prog.all (avoids r) = Bool.true) (data : MemoryAs s r count word) :
    MemoryAs (relabel n.symm t) r count word :=
  source_memory (names := n) np (keep ran unchanged (target_memory (names := v) vp data))

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) caps body s t ∧ t.mem "out" 0 = bf nan16 := by
  let M := backend rest
  obtain ⟨a, prep, inputData, output⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceProjection.execute rest (relabel v.symm s) (input_at input)
  have projecting := ReferenceProjectionSource.execute M s a prep
  obtain ⟨b, guardRun, cos, sin, mask⟩ := guard rest (relabel v a)
  have data : local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceCastWords.KeyPending (relabel n.symm b) :=
    ⟨moved guardRun (by decide +kernel) (by decide +kernel) (by decide +kernel) inputData.input,
      moved guardRun (by decide +kernel) (by decide +kernel) (by decide +kernel) inputData.queryProjection,
      moved guardRun (by decide +kernel) (by decide +kernel) (by decide +kernel) inputData.queryGain,
      moved guardRun (by decide +kernel) (by decide +kernel) (by decide +kernel) inputData.queryHeads,
      moved guardRun (by decide +kernel) (by decide +kernel) (by decide +kernel) inputData.keyProjection,
      moved guardRun (by decide +kernel) (by decide +kernel) (by decide +kernel) inputData.keyGain,
      moved guardRun (by decide +kernel) (by decide +kernel) (by decide +kernel) inputData.keyHeads,
      moved guardRun (by decide +kernel) (by decide +kernel) (by decide +kernel) inputData.output⟩
  have out := moved guardRun (by decide +kernel : v.regions "vto_copy_6" = "vto_copy_6")
    (by decide +kernel) (by decide +kernel) output
  have cosPort : n.regions "vto_copy_14" = "vto_copy_17" := by decide +kernel
  have sinPort : n.regions "vto_copy_15" = "vto_copy_18" := by decide +kernel
  have maskPort : n.regions "vwhere" = "vwhere" := by decide +kernel
  obtain ⟨t, checked, result⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceExecution.after_guard rest (relabel n.symm b) data out c d
    (source_memory (names := n) cosPort cos) (source_memory (names := n) sinPort sin)
    (fun i _ => TrigonometricProfile.cosine_finite (angle_finite i).choose_spec)
    (fun i _ => TrigonometricProfile.sine_finite (angle_finite i).choose_spec)
    (source_memory (names := n) maskPort mask)
  have run := ReferenceTailSource.execute M b t (pin checked tail_layout.symm)
  have ready := concatenate_prefix (body := body) (offset := 75) (count := 115) projecting guardRun
  have outPort : n.regions "out" = "out" := by decide +kernel
  have read := relabel_mem n t "out" 0
  rw [outPort] at read
  exact ⟨relabel n t, concatenate_tail (body := body) (offset := 190) ready (pin run full_tail), read.trans result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.ReferenceExecution
