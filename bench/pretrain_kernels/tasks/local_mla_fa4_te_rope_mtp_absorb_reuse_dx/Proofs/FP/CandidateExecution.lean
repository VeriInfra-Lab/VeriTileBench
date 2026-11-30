import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_dx.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_reuse_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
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
set_option maxHeartbeats 30000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev slice (c : List ComputeStmt) (start count : Nat) := (c.drop start).take count
private abbrev chunk := slice body

private theorem tail_source : slice local_mla_fa4_te_rope_thd_absorb_reuse_dx.Kernels.candidate.surfaceBody 311 984 = chunk 311 984 := rfl
private theorem layout : body.take 311 ++ chunk 311 984 = body := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, prep, data, saved, q, k, coefficient⟩ := CandidatePrefix.execute (withLog (profile rest)) s input
    (literal_key_width rest _)
  obtain ⟨t, run, word⟩ := local_mla_fa4_te_rope_thd_absorb_reuse_dx.CandidateExecution.finish rest a data saved coefficient
    (keep prep (by decide +kernel) gradient) q k
  exact ⟨t, pin (prep.concat (pin run tail_source)) layout, word⟩

#axiomsClean execute
end

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_reuse_dx.CandidateExecution
