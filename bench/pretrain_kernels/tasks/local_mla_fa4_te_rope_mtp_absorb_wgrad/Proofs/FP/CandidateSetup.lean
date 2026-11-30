import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateProjectionSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateProjectionSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateProjectionSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateSetupSource.Slice

import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateSetup

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_wgrad.CandidateSetup

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared (zero_move)
open local_mla_fa4_absorb_varlen_wgrad.CandidateForward (move_score)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 24000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

private theorem input_at {s : State Word} (input : Inputs s) :
    Inputs (relabel CandidateProjectionSource.names.symm s) :=
  ⟨source_memory rfl input.wq, source_memory rfl input.gq, source_memory rfl input.projQ,
    source_memory rfl input.wk, source_memory rfl input.gk, source_memory rfl input.projK,
    source_memory rfl input.wo, source_memory rfl input.tokens⟩

private theorem project_at {p : Renaming} {s : State Word}
    (q : p.regions "candidate_vmm_1" = "candidate_vmm_1")
    (k : p.regions "candidate_vmm_2" = "candidate_vmm_2")
    (n : p.regions "candidate_vto_copy_24" = "candidate_vto_copy_24")
    (h : p.regions "candidate_vto_copy_20" = "candidate_vto_copy_20")
    (o : p.regions "candidate_vto_copy_6" = "candidate_vto_copy_6")
    (data : local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.Result s) : local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.Result (relabel p s) :=
  ⟨target_memory q data.query, target_memory k data.latent, target_memory n data.normalized,
    target_memory h data.keyHeads, target_memory o data.outputWeight⟩

private theorem after_rotary {M : Algebra Word} {s t : State Word}
    (ran : Trace M caps (chunk 186 125) s t) (data : local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.Result s) :
    local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.Result t :=
  ⟨keep ran (by decide +kernel) data.query, keep ran (by decide +kernel) data.latent,
    keep ran (by decide +kernel) data.normalized, keep ran (by decide +kernel) data.keyHeads,
    keep ran (by decide +kernel) data.outputWeight⟩

namespace Projection

open CandidateProjectionSource (donor target slice former limits names join)

private theorem donorLayout :
    slice donor 0 75 ++ (slice donor 75 75 ++ (slice donor 150 36)) =
      slice donor 0 186 := rfl

private theorem targetLayout :
    slice target 0 75 ++ (slice target 75 75 ++ (slice target 150 36)) =
      slice target 0 186 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 0 186) (slice target 0 186) :=
  donorLayout ▸ targetLayout ▸ join CandidateProjectionSource.Part1.correspondence (join CandidateProjectionSource.Part2.correspondence (CandidateProjectionSource.Part3.correspondence))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 0 186) :=
  donorLayout ▸ append (CandidateProjectionSource.Part1.bounded M) (append (CandidateProjectionSource.Part2.bounded M) (CandidateProjectionSource.Part3.bounded M))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 0 186) (relabel names.symm s) t) :
    Trace M limits (slice target 0 186) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

end Projection

namespace Rotation

open CandidateRotationSource (donor target slice former limits names join)

private theorem donorLayout :
    slice donor 186 30 ++ (slice donor 216 20 ++ (slice donor 236 25 ++ (slice donor 261 5 ++ (slice donor 266 20 ++ (slice donor 286 25))))) =
      slice donor 186 125 := rfl

private theorem targetLayout :
    slice target 186 30 ++ (slice target 216 20 ++ (slice target 236 25 ++ (slice target 261 5 ++ (slice target 266 20 ++ (slice target 286 25))))) =
      slice target 186 125 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 186 125) (slice target 186 125) :=
  donorLayout ▸ targetLayout ▸ join CandidateRotationSource.Part1.correspondence (join CandidateRotationSource.Part2.correspondence (join CandidateRotationSource.Part3.correspondence (join CandidateRotationSource.Part4.correspondence (join CandidateRotationSource.Part5.correspondence (CandidateRotationSource.Part6.correspondence)))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 186 125) :=
  donorLayout ▸ append (CandidateRotationSource.Part1.bounded M) (append (CandidateRotationSource.Part2.bounded M) (append (CandidateRotationSource.Part3.bounded M) (append (CandidateRotationSource.Part4.bounded M) (append (CandidateRotationSource.Part5.bounded M) (CandidateRotationSource.Part6.bounded M)))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 186 125) (relabel names.symm s) t) :
    Trace M limits (slice target 186 125) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

end Rotation


private theorem layout :
    body.take 186 ++ (chunk 186 125 ++ chunk 311 26) = body.take 337 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (width : (backend rest).literal (some .fp32) .real 512.0 =
      VeriTile.Triton.FP.PermutePair.store32 local_mla_fa4_absorb_fwd.NormalizationWords.keyWidth) :
    ∃ t, Trace (backend rest) caps (body.take 337) s t ∧ local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateScorePack.Ready t := by
  let M := backend rest
  let prep := CandidateProjectionSource.names
  let rot := CandidateRotationSource.names
  let setup := CandidateSetupSource.names
  obtain ⟨a, projection, data⟩ := local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateProjection.execute rest (relabel prep.symm s)
    (input_at input) width
  let a' := relabel prep a
  have first := Projection.execute M s a projection
  have qk := project_at (p := prep) rfl rfl rfl rfl rfl data
  obtain ⟨b, rotary, q, k⟩ := local_mla_fa4_te_rope_thd_absorb_wgrad.FullRotaryPrefix.execute rest Bool.true (relabel rot.symm a')
    (source_memory (names := rot) rfl qk.query) (source_memory (names := rot) rfl qk.latent)
  let b' := relabel rot b
  have second := Rotation.execute M a' b rotary
  have projected := project_at (p := setup.symm) rfl rfl rfl rfl rfl (after_rotary second qk)
  obtain ⟨c, prepScores, ready⟩ := local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateSetup.finish rest (relabel setup.symm b') projected
    (source_memory (names := setup) rfl (keep (first.concat second) (by decide +kernel) gradient))
    (zero_move (p := setup.symm) rfl (zero_move (p := rot) rfl q))
    (zero_move (p := setup.symm) rfl (zero_move (p := rot) rfl k))
  let c' := relabel setup c
  have third := CandidateSetupSource.Slice.execute M b' c prepScores
  have realigned : local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateScorePack.Ready c' := ⟨
    move_score (p := setup) rfl ready.query, move_score (p := setup) rfl ready.key,
    target_memory (names := setup) rfl ready.value,
    target_memory (names := setup) rfl ready.upstream,
    target_memory (names := setup) rfl ready.normalized⟩
  exact ⟨c', pin (first.concat (second.concat third)) layout, realigned⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_wgrad.CandidateSetup
