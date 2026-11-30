import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateTailSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateTailSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateTailSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateTailSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateTailSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateTailSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateSuffix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateSetup

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_wgrad.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile literal_key_width)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 24000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

namespace Tail

open CandidateTailSource (donor target slice former limits names join)

private theorem donorLayout :
    slice donor 337 100 ++ (slice donor 437 100 ++ (slice donor 537 100 ++ (slice donor 637 100 ++ (slice donor 737 100 ++ (slice donor 837 65))))) =
      slice donor 337 565 := rfl

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 337 565) :=
  donorLayout ▸ append (CandidateTailSource.Part1.bounded M) (append (CandidateTailSource.Part2.bounded M) (append (CandidateTailSource.Part3.bounded M) (append (CandidateTailSource.Part4.bounded M) (append (CandidateTailSource.Part5.bounded M) (CandidateTailSource.Part6.bounded M)))))

private theorem same_source : slice donor 337 565 = slice target 337 565 := rfl

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 337 565) s t) :
    Trace M limits (slice target 337 565) s t := by
  have fixed : sourceBounds names limits = limits := rfl
  have valid := trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe
  exact pin ⟨ran.ran, fixed ▸ valid⟩ same_source

end Tail

private theorem layout : body.take 337 ++ chunk 337 565 = body := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  let p := profile rest
  obtain ⟨a, setup, ready⟩ := CandidateSetup.execute (withLog p) s input gradient (literal_key_width rest _)
  obtain ⟨t, suffix, result⟩ := local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateSuffix.execute p a ready
  exact ⟨t, pin (setup.concat (Tail.execute (machine rest) a t suffix)) layout, result⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_wgrad.CandidateExecution
