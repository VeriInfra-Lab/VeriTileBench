import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedForward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedCandidateTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedCandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx
open AdjointModel (machine profile)
open CandidateTraceSource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 23500000

private theorem final_slice : slice targetBody 1030 304 = targetBody.drop 1030 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (data : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let cfg := profile rest
  let fwd := withLog cfg
  obtain ⟨a, prefixTrace, prepared⟩ := ReusedCandidatePreparation.execute fwd s data
    (AdjointModel.literal_key_width rest _)
  obtain ⟨b, forward, saved, logs, outputs⟩ := ReusedForward.execute cfg a prepared
  have left := concatenate_prefix (body := targetBody) (offset := 320) (count := 300) prefixTrace forward
  obtain ⟨c, setup, ready⟩ := ReusedCandidateSetup.execute fwd b saved (keep left (by decide +kernel) gradient)
  obtain ⟨d, backward, grads⟩ := ReusedBackward.execute fwd c ready
    (ReusedBackward.carry setup (by decide +kernel) logs) (keep setup (by decide +kernel) outputs)
  have restore := ReusedForward.keep_prepared (setup.concat backward) saved (by decide +kernel)
  obtain ⟨t, tail, zero⟩ := ReusedCandidateTail.execute rest d grads restore.projections.saved
    restore.projections.keyHeads restore.projections.sine restore.projections.cosine
  have throughSetup := concatenate_prefix (body := targetBody) (offset := 620) (count := 26) left setup
  have throughBackward := concatenate_prefix (body := targetBody) (offset := 646) (count := 384) throughSetup backward
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 1030) throughBackward (pin tail final_slice), zero⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedCandidateExecution
