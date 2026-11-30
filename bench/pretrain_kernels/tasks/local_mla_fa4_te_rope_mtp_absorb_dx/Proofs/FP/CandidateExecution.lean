import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_dx.Proofs.FP.CandidateRotationSource.Execute

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile literal_key_width)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared (zero_move)
open local_mla_fa4_te_rope_thd_absorb_dx.CandidateSetup (project keep_projected keep_saved finish_setup rename_finite)

noncomputable section
set_option maxRecDepth 41000
set_option maxHeartbeats 24000000

private abbrev donor := local_mla_fa4_te_rope_thd_absorb_dx.Kernels.candidate.surfaceBody
private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev slice (program : List ComputeStmt) (offset count : Nat) := (program.drop offset).take count

private theorem unchanged_projection : donor.take 186 = body.take 186 := rfl
private theorem unchanged_finish : slice donor 311 26 = slice body 311 26 := rfl
private theorem unchanged_tail : slice donor 337 869 = slice body 337 869 := rfl
private theorem layout :
    body.take 186 ++ (slice body 186 125 ++ (slice body 311 26 ++ slice body 337 869)) = body := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  let config := withLog (profile rest)
  let M := machine rest
  let rot := CandidateRotationSource.names
  obtain ⟨a, prep, projected, saved⟩ := project config s input (literal_key_width rest _)
  have before : Trace M caps (body.take 186) s a := pin prep unchanged_projection
  obtain ⟨b, rr, query, key, coeff⟩ := local_mla_fa4_te_rope_thd_absorb_dx.RotaryCoefficients.execute config Bool.true (relabel rot.symm a)
    (source_memory (names := rot) rfl projected.query) (source_memory (names := rot) rfl projected.latent)
  have rotation := CandidateRotationSource.execute M a b rr
  obtain ⟨u, packed, ready⟩ := finish_setup config (relabel rot b)
    (keep_projected rotation projected (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (keep_saved rotation saved (by decide +kernel))
    ⟨rename_finite (n := rot) rfl coeff.queryCos, rename_finite (n := rot) rfl coeff.querySin,
      rename_finite (n := rot) rfl coeff.keyCos, rename_finite (n := rot) rfl coeff.keySin⟩
    (keep (before.concat rotation) (by decide +kernel) gradient)
    (zero_move (p := rot) rfl query) (zero_move (p := rot) rfl key)
  have pack : Trace M caps (slice body 311 26) (relabel rot b) u := pin packed unchanged_finish
  obtain ⟨t, restRun, word⟩ := local_mla_fa4_te_rope_thd_absorb_dx.CandidateExecution.finish rest u ready
  have tail : Trace M caps (slice body 337 869) u t := pin restRun unchanged_tail
  exact ⟨t, pin (before.concat (rotation.concat (pack.concat tail))) layout, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_dx.CandidateExecution
