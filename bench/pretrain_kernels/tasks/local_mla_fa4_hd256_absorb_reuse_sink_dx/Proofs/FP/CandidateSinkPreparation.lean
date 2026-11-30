import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Casts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.NormalizedQueryAndKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceSink
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateSinkPreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open CandidatePrefixSource (targetBody limits slice names)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 8500000
attribute [local irreducible] Transfers

private abbrev raw (s : State Word) := MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)
private abbrev sinkAt (s : State Word) := MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16)
private abbrev oldBody := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev oldBounds := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds

private def registers : List (RegName × RegName) :=
  [("r15_z","r16_z"), ("r16_z","r17_z"), ("r17_z","r15_z"),
    ("r15_value","r16_value"), ("r16_value","r17_value"), ("r17_value","r15_value")]

private def sinkNames : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    (Equiv.swap ("vmul_7" : RegionName) "candidate_vmul_7").trans
      (Equiv.swap ("vto_copy_14" : RegionName) "candidate_vto_copy_14")⟩

private theorem sink_code : ProgramCorrespondence sinkNames (slice oldBody 75 10) (slice targetBody 80 10) := by
  prove_reduction_correspondence

private theorem sink_capacity (r : RegionName)
    (present : r ∈ (["parameter7", "vmul_7", "vto_copy_14"] : List RegionName)) :
    oldBounds r = sourceBounds sinkNames limits r := by
  have checked : (["parameter7", "vmul_7", "vto_copy_14"] : List RegionName).all
      (fun r => decide (oldBounds r = sourceBounds sinkNames limits r)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem sink_bounds (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds sinkNames limits) (slice oldBody 75 10) := by
  prove_bound_transfer sink_capacity

private theorem keep {M : Algebra Word} {body : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (run : Trace M limits body s t) (frame : body.all (avoids r) = Bool.true)
    (data : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i hi => (preserved M r i body frame s t run.ran).trans (data i hi)

private theorem undo (ren : Renaming) (s : State Word) : relabel ren.symm (relabel ren s) = s := by
  have swap : ren.symm.symm = ren := by cases ren; simp only [Renaming.symm, Equiv.symm_symm]
  have inverse := relabel_inverse ren.symm s
  rwa [swap] at inverse

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) (sink : raw s) :
    ∃ t, Trace (arithmetic rest) limits (targetBody.take 266) s t ∧
      local_mla_fa4_hd256_absorb_dx.CandidateRotary.Ready (relabel names.symm t) ∧
      local_mla_fa4_hd256_absorb_dx.CandidateSaved.Saved (relabel names.symm t) ∧ sinkAt t := by
  let M := arithmetic rest
  let seed := relabel names.symm s
  have sourceInput : Inputs seed :=
    ⟨source_memory (names := names) (source := "parameter0") (target := "parameter0") (by decide +kernel) input.wq,
      source_memory (names := names) (source := "parameter1") (target := "parameter1") (by decide +kernel) input.gq,
      source_memory (names := names) (source := "parameter2") (target := "parameter2") (by decide +kernel) input.projQ,
      source_memory (names := names) (source := "parameter3") (target := "parameter3") (by decide +kernel) input.wk,
      source_memory (names := names) (source := "parameter4") (target := "parameter4") (by decide +kernel) input.gk,
      source_memory (names := names) (source := "parameter5") (target := "parameter5") (by decide +kernel) input.projK,
      source_memory (names := names) (source := "parameter6") (target := "parameter6") (by decide +kernel) input.wo,
      source_memory (names := names) (source := "input0") (target := "input0") (by decide +kernel) input.tokens⟩
  obtain ⟨oldCast, castRun, p⟩ := local_mla_fa4_hd256_absorb_dx.CandidatePreparation.execute rest seed sourceInput
    (source_memory (names := names) (source := "input1") (target := "input1") (by decide +kernel) gradient)
  let a := relabel names oldCast
  have initial := CandidatePrefixSource.Casts.transport M s oldCast castRun
  obtain ⟨sinkState, sinkRun, sinkWord⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceSink.narrow_sink
    (withBf16Sums (withKeyWidth rest)) (relabel sinkNames.symm a)
    (source_memory (names := sinkNames) (source := "parameter7") (target := "parameter7") (by decide +kernel)
      (keep initial (by decide +kernel) sink))
  let b := relabel sinkNames sinkState
  have inserted := sink_code.transfer_trace M limits a sinkState sinkRun.ran
    (trace M oldBounds (sourceBounds sinkNames limits) _ (sink_bounds M) _ sinkRun.safe)
  have savedSink : sinkAt b :=
    target_memory (names := sinkNames) (target := "candidate_vto_copy_14") (by decide +kernel) sinkWord
  have data0 :=
    source_memory (names := names) (source := "input0") (target := "input0") (by decide +kernel)
      (keep inserted (by decide +kernel)
        (target_memory (names := names) (source := "input0") (target := "input0") (by decide +kernel) p.tokens))
  have data1 :=
    source_memory (names := names) (source := "candidate_vto_copy") (target := "candidate_vto_copy") (by decide +kernel)
      (keep inserted (by decide +kernel)
        (target_memory (names := names) (source := "candidate_vto_copy") (target := "candidate_vto_copy") (by decide +kernel) p.queryWeight))
  have data2 :=
    source_memory (names := names) (source := "candidate_vto_copy_1") (target := "candidate_vto_copy_1") (by decide +kernel)
      (keep inserted (by decide +kernel)
        (target_memory (names := names) (source := "candidate_vto_copy_1") (target := "candidate_vto_copy_1") (by decide +kernel) p.queryGain))
  have data3 :=
    source_memory (names := names) (source := "candidate_vto_copy_2") (target := "candidate_vto_copy_2") (by decide +kernel)
      (keep inserted (by decide +kernel)
        (target_memory (names := names) (source := "candidate_vto_copy_2") (target := "candidate_vto_copy_2") (by decide +kernel) p.queryHeads))
  have data4 :=
    source_memory (names := names) (source := "candidate_vto_copy_3") (target := "candidate_vto_copy_3") (by decide +kernel)
      (keep inserted (by decide +kernel)
        (target_memory (names := names) (source := "candidate_vto_copy_3") (target := "candidate_vto_copy_3") (by decide +kernel) p.keyWeight))
  have data5 :=
    source_memory (names := names) (source := "candidate_vto_copy_4") (target := "candidate_vto_copy_4") (by decide +kernel)
      (keep inserted (by decide +kernel)
        (target_memory (names := names) (source := "candidate_vto_copy_4") (target := "candidate_vto_copy_4") (by decide +kernel) p.keyGain))
  have data6 :=
    source_memory (names := names) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_5") (by decide +kernel)
      (keep inserted (by decide +kernel)
        (target_memory (names := names) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_5") (by decide +kernel) p.keyHeads))
  have data7 :=
    source_memory (names := names) (source := "candidate_vto_copy_6") (target := "candidate_vto_copy_6") (by decide +kernel)
      (keep inserted (by decide +kernel)
        (target_memory (names := names) (source := "candidate_vto_copy_6") (target := "candidate_vto_copy_6") (by decide +kernel) p.outputWeight))
  have data8 :=
    source_memory (names := names) (source := "input1") (target := "input1") (by decide +kernel)
      (keep inserted (by decide +kernel)
        (target_memory (names := names) (source := "input1") (target := "input1") (by decide +kernel) p.gradient))
  have afterCast : local_mla_fa4_hd256_absorb_dx.CandidatePreparation.Ready (relabel names.symm b) :=
    ⟨data0, data1, data2, data3, data4, data5, data6, data7, data8⟩
  obtain ⟨oldFinal, rotation, reads, norm⟩ := local_mla_fa4_hd256_absorb_dx.CandidateSaved.execute_prepared rest (relabel names.symm b) afterCast
  let t := relabel names oldFinal
  have rotated := CandidatePrefixSource.NormalizedQueryAndKey.transport M b oldFinal rotation
  have first := concatenate_prefix (body := targetBody) (offset := 80) (count := 10) initial inserted
  have completed := concatenate_prefix (body := targetBody) (offset := 90) (count := 176) first rotated
  exact ⟨t, completed, (undo names oldFinal).symm ▸ reads, (undo names oldFinal).symm ▸ norm,
    keep rotated (by decide +kernel) savedSink⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateSinkPreparation
