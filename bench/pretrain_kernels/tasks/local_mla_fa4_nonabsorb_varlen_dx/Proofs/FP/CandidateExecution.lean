import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open CandidateReverseCommon (body bounds chunk)
open CandidateTail (segmentConfiguration same_machine)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 21000000

private theorem segment_layout : chunk 338 164 ++ chunk 502 228 = chunk 338 392 := rfl

attribute [local irreducible] relabel in
private theorem active_after_relabel {n : Renaming} {s : State Word}
    (active : local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation.Active s) :
    local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation.Active (relabel n.symm (relabel n s)) := by
  have involution : n.symm.symm = n := by cases n; rfl
  have inverse := relabel_inverse n.symm s
  rw [involution] at inverse
  rw [inverse]
  exact active

attribute [local irreducible] Kernels.candidate relabel CandidateForwardSource.names in
theorem after_pack (rest : Algebra Word) (s : State Word)
    (packed : local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.Packed
      (relabel CandidateForwardSource.names.symm s))
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) bounds (chunk 338 392) s t ∧ CandidateAdjoints.Result t := by
  let config := segmentConfiguration rest
  let n := CandidateForwardSource.names
  obtain ⟨c, forward, active⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation.after_pack
    config (relabel n.symm s) packed
    (source_memory (names := n) (by decide +kernel) gradient)
  let c' := relabel n c
  have probabilities := CandidateForwardSource.execute
    (local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation.machine config) s c forward
  have ready : CandidateReverseCommon.Inputs c' :=
    CandidateReverseCommon.of_forward (active_after_relabel (n := n) active)
  obtain ⟨d, backward, tiles⟩ := CandidateAdjoints.execute config c' ready
  refine ⟨d, ?_, tiles⟩
  rw [← same_machine rest]
  exact pin (probabilities.concat backward) segment_layout

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) bounds body s t ∧ t.mem "out" 0 = bf plus16 := by
  let cfg := withBf16Add (segmentConfiguration rest)
  obtain ⟨a, stem, fields⟩ := CandidateForward.project cfg s input
  have stored := CandidateSaved.readback cfg s a input stem fields
  obtain ⟨b, pack, packed⟩ := CandidateForward.pack cfg a fields
  have through338 : Trace (machine rest) bounds (body.take 338) s b := by
    rw [← same_machine rest]
    exact concatenate_prefix (body := body) (offset := 250) (count := 88) stem pack
  obtain ⟨d, backward, tiles⟩ := after_pack rest b packed (keep through338 (by decide +kernel) gradient)
  have through730 := concatenate_prefix (body := body) (offset := 338) (count := 392) through338 backward
  have packing : Trace (machine rest) bounds (chunk 250 88) a b := by
    rw [← same_machine rest]
    exact pack
  have trailing := packing.concat backward
  obtain ⟨t, writeback, value⟩ := CandidateTail.execute rest d tiles
    (CandidateSaved.carry trailing (by decide +kernel) stored)
    (keep trailing (by decide +kernel) fields.headWeights)
    (finite_keep trailing (by decide +kernel) fields.cosine)
    (finite_keep trailing (by decide +kernel) fields.sine)
  exact ⟨t, concatenate_tail (body := body) (offset := 730) through730 writeback, value⟩

#axiomsClean after_pack
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateExecution
