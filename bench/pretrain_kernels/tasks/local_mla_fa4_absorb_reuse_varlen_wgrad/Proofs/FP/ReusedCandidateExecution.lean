import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedBackwardTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedWriteSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedCandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine profile literal_key_width)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 19000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

private theorem layout : body.take 983 ++ chunk 983 17 = body := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  let p := profile rest
  let f := withLog p
  let M := machine rest
  let n := ReusedWriteSource.names
  obtain ⟨a, front, ready, normalized⟩ := ReusedForwardTrace.execute p s input gradient (literal_key_width rest _)
  obtain ⟨b, back, key, value, coeff⟩ := ReusedBackwardTrace.execute f a ready normalized
  obtain ⟨t, write, first⟩ := local_mla_fa4_absorb_varlen_wgrad.CandidateExecution.writeGradients f
    (relabel n.symm b) (source_memory (names := n) rfl key) (source_memory (names := n) rfl value)
    (source_memory (names := n) rfl coeff)
  have run := ReusedWriteSource.Slice.execute M b t write
  have before := concatenate_prefix (body := body) (offset := 646) (count := 337) front back
  exact ⟨relabel n t, pin (before.concat run) layout, (relabel_mem n t "out" 0).trans first⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedCandidateExecution
