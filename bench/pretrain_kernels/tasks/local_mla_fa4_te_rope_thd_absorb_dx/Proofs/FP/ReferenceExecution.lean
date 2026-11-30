import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferenceLogitPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferenceTailTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferencePrefixSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferencePrefixSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferencePrefixSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferencePrefixSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferencePrefixSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferencePrefixSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferenceTailSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferenceTailSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferenceTailSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.ReferenceTailSource.Part4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic fp bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)

noncomputable section
set_option maxRecDepth 41000
set_option maxHeartbeats 23000000

private abbrev body := Kernels.original.surfaceBody
private abbrev caps := BufferBounds.bounds

private theorem input_at {s : State Word} (input : Inputs s) :
    Inputs (relabel ReferencePrefixSource.names.symm s) :=
  ⟨source_memory rfl input.wq, source_memory rfl input.gq, source_memory rfl input.projQ,
    source_memory rfl input.wk, source_memory rfl input.gk, source_memory rfl input.projK,
    source_memory rfl input.wo, source_memory rfl input.tokens⟩

namespace Prelude
open ReferencePrefixSource (donor target slice former limits names join)

private theorem donorLayout :
    slice donor 0 80 ++ (slice donor 80 47 ++ (slice donor 127 30 ++ (slice donor 157 38 ++ (slice donor 195 114 ++ (slice donor 309 115))))) = slice donor 0 424 := rfl

private theorem targetLayout :
    slice target 0 80 ++ (slice target 80 47 ++ (slice target 127 30 ++ (slice target 157 38 ++ (slice target 195 114 ++ (slice target 309 115))))) = slice target 0 424 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 0 424) (slice target 0 424) :=
  donorLayout ▸ targetLayout ▸ join ReferencePrefixSource.Part1.correspondence (join ReferencePrefixSource.Part2.correspondence (join ReferencePrefixSource.Part3.correspondence (join ReferencePrefixSource.Part4.correspondence (join ReferencePrefixSource.Part5.correspondence (ReferencePrefixSource.Part6.correspondence)))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 0 424) :=
  donorLayout ▸ append (ReferencePrefixSource.Part1.bounded M) (append (ReferencePrefixSource.Part2.bounded M) (append (ReferencePrefixSource.Part3.bounded M) (append (ReferencePrefixSource.Part4.bounded M) (append (ReferencePrefixSource.Part5.bounded M) (ReferencePrefixSource.Part6.bounded M)))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 0 424) (relabel names.symm s) t) :
    Trace M limits (slice target 0 424) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

end Prelude

namespace Adjoints
open ReferenceTailSource (donor target slice former limits names join)

private theorem donorLayout :
    slice donor 411 45 ++ (slice donor 456 110 ++ (slice donor 566 102 ++ (slice donor 668 96))) = slice donor 411 353 := rfl

private theorem targetLayout :
    slice target 424 45 ++ (slice target 469 110 ++ (slice target 579 102 ++ (slice target 681 96))) = slice target 424 353 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 411 353) (slice target 424 353) :=
  donorLayout ▸ targetLayout ▸ join ReferenceTailSource.Part1.correspondence (join ReferenceTailSource.Part2.correspondence (join ReferenceTailSource.Part3.correspondence (ReferenceTailSource.Part4.correspondence)))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 411 353) :=
  donorLayout ▸ append (ReferenceTailSource.Part1.bounded M) (append (ReferenceTailSource.Part2.bounded M) (append (ReferenceTailSource.Part3.bounded M) (ReferenceTailSource.Part4.bounded M)))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 411 353) (relabel names.symm s) t) :
    Trace M limits (slice target 424 353) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

end Adjoints

private theorem layout : body.take 424 ++ (body.drop 424).take 353 = body := rfl

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sums : local_mla_fa4_absorb_varlen_dx.ReferenceTailDense.HasBf16Sums (arithmetic (primitive rest)))
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) caps body s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let M := backend rest
  let n := ReferencePrefixSource.names
  let q := ReferenceTailSource.names
  obtain ⟨a, initial, nan⟩ := ReferenceLogitPrefix.execute rest Bool.false
    (relabel n.symm s) (input_at input) divisor
  let a' := relabel n a
  have first := Prelude.execute M s a initial
  have nan' : (relabel q.symm a').mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem q.symm a' "vsoftmax" 0).trans ((relabel_mem n a "vsoftmax" 0).trans nan)
  obtain ⟨t, rest, out⟩ := ReferenceTailTrace.execute rest (relabel q.symm a') nan' sums
  have tail := Adjoints.execute M a' t rest
  exact ⟨relabel q t, pin (first.concat tail) layout, (relabel_mem q t "out" 0).trans out⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.ReferenceExecution
