import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkPreparationTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MaskReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkLogits
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceSink

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf oldCausalWord witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest scale narrow trace_and_readback)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private def sinkNames : Renaming :=
  Renaming.registerOnly ((List.formPerm (["r17_z", "r16_z", "r15_z"] : List RegName)).trans
    (List.formPerm (["r17_value", "r16_value", "r15_value"] : List RegName)))

private def maskNames : Renaming :=
  Renaming.registerOnly ((List.formPerm (["r17_z", "r19_z", "r18_z"] : List RegName)).trans
    (List.formPerm (["r17_value", "r19_value", "r18_value"] : List RegName)))

private theorem sink_source :
    ProgramCorrespondence sinkNames
      ((scale 8 "vmul_7").surfaceBody ++ (narrow 8 "vmul_7" "vto_copy_14").surfaceBody) (slice 75 10) := by
  prove_register_correspondence

private theorem mask_source :
    ProgramCorrespondence maskNames
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 90).take 9) (slice 85 9) := by
  prove_register_correspondence

private theorem source_layout : slice 75 10 ++ slice 85 9 = slice 75 19 := rfl

attribute [local irreducible] relabel Kernels.original in
theorem narrow_sink (rest : Algebra Word) (s : State Word)
    (raw : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (model rest) limits (slice 75 10) s t ∧
      MemoryAs t "vto_copy_14" 8 (fun _ => bf negativeInf16) := by
  let seed := relabel sinkNames.symm s
  have sink : MemoryAs seed "parameter7" 8 (fun _ => fp negativeInfinity) :=
    source_memory (names := sinkNames) (source := "parameter7") (by decide +kernel) raw
  obtain ⟨a, first, sinkWords, _⟩ := trace_and_readback rest (sourceBounds sinkNames limits)
    "vmul_7" "vto_copy_14" seed (by decide +kernel) (by decide +kernel) (by decide +kernel) sink
  let b := relabel sinkNames a
  have before : Trace (model rest) limits (slice 75 10) s b :=
    sink_source.transfer_trace (model rest) limits s a first.ran first.safe
  have saved : MemoryAs b "vto_copy_14" 8 (fun _ => bf negativeInf16) :=
    target_memory (names := sinkNames) (target := "vto_copy_14") (by decide +kernel) sinkWords
  exact ⟨b, before, saved⟩

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (raw : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (model rest) limits (slice 75 19) s t ∧
      MemoryAs t "vto_copy_14" 8 (fun _ => bf negativeInf16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  obtain ⟨b, before, saved⟩ := narrow_sink rest s raw
  obtain ⟨t, masks, words, _⟩ := local_mla_fa4_nonabsorb_sink_fwd.MaskReuse.execute_mask
    (witnessRest (projectionRest (literalRest rest))) (sourceBounds maskNames limits)
    (relabel maskNames.symm b) (by decide +kernel) (by decide +kernel)
  have masked : Trace (model rest) limits (slice 85 9) b (relabel maskNames t) :=
    mask_source.transfer_trace (model rest) limits b t masks.ran masks.safe
  exact ⟨relabel maskNames t, source_layout ▸ before.concat masked,
    fun i live => (preserved (model rest) "vto_copy_14" i _ (by decide +kernel) b _ masked.ran).trans (saved i live),
    target_memory (names := maskNames) (target := "vmasked_fill") (by decide +kernel) words⟩

#axiomsClean narrow_sink
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceSink
