import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.ReferenceSink

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceSink

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_fp oldCausalWord witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation
  (model literalRest scale narrow runScale runNarrow scale_safe narrow_safe scaled_sink)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend normalization_backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 15500000

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev slice (offset count : Nat) := (body.drop offset).take count
private abbrev oldBody := local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody

private def scaleNames : Renaming := Renaming.registerOnly
  ((Equiv.swap "r16_z" "r15_z").trans (Equiv.swap "r16_value" "r15_value"))

private def narrowNames : Renaming := Renaming.registerOnly
  ((Equiv.swap "r17_z" "r16_z").trans (Equiv.swap "r17_value" "r16_value"))

private def maskNames : Renaming := Renaming.registerOnly
  ((List.formPerm (["r17_z", "r19_z", "r18_z"] : List RegName)).trans
    (List.formPerm (["r17_value", "r19_value", "r18_value"] : List RegName)))

private theorem scale_code : ProgramCorrespondence scaleNames (scale 8 "vmul_7").surfaceBody (slice 75 5) := by
  prove_register_correspondence

private theorem narrow_code :
    ProgramCorrespondence narrowNames (narrow 8 "vmul_7" "vto_copy_14").surfaceBody (slice 80 5) := by
  prove_register_correspondence

private theorem mask_code :
    ProgramCorrespondence maskNames ((oldBody.drop 90).take 9) (slice 85 9) := by
  prove_register_correspondence

private theorem layout : slice 75 5 ++ (slice 80 5 ++ slice 85 9) = slice 75 19 := rfl

private theorem narrow_read (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "vmul_7" 8 (fun _ => fp negativeInfinity)) :
    MemoryAs (runNarrow (model rest) 8 "vmul_7" "vto_copy_14" s).val
      "vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16) := by
  intro i live
  simp only [runNarrow]
  rw [dense_at 8 "vto_copy_14"
    (fun j : TileIndex [8] => Cell.mk .bf16
      ((model rest).cast none .real .bf16 ((model rest).fp32Load ((s.mem "vmul_7" j.1.val).read .real))))
    _ i live, input i live, read_fp]
  exact congrArg bf (by decide +kernel : FP.cast .bf16 .ieeeValue negativeInfinity = SinkLogits.negativeInf16)

attribute [local irreducible] runScale runNarrow relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) limits (slice 75 19) s t ∧
      MemoryAs t "vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  let cfg := withBf16Sums rest
  let M := model cfg
  let scaleSeed := relabel scaleNames.symm s
  let a := runScale M 8 "vmul_7" scaleSeed
  have scaling : Trace M (sourceBounds scaleNames limits) (scale 8 "vmul_7").surfaceBody scaleSeed a.val :=
    ⟨a.property, scale_safe M 8 "vmul_7" scaleSeed _ (by decide +kernel) (by decide +kernel)⟩
  have scaleRun := scale_code.transfer_trace M limits s a.val scaling.ran scaling.safe
  let scaledState := relabel scaleNames a.val
  have scaled : MemoryAs a.val "vmul_7" 8 (fun _ => fp negativeInfinity) :=
    fun i live => scaled_sink cfg 8 "vmul_7" scaleSeed i live
      (source_memory (names := scaleNames) (source := "parameter7") (by decide +kernel) sink i live)
  let narrowSeed := relabel narrowNames.symm scaledState
  let b := runNarrow M 8 "vmul_7" "vto_copy_14" narrowSeed
  have narrowing : Trace M (sourceBounds narrowNames limits) (narrow 8 "vmul_7" "vto_copy_14").surfaceBody narrowSeed b.val :=
    ⟨b.property, narrow_safe M 8 "vmul_7" "vto_copy_14" narrowSeed _ (by decide +kernel) (by decide +kernel)⟩
  have narrowRun := narrow_code.transfer_trace M limits scaledState b.val narrowing.ran narrowing.safe
  have sinkWord := narrow_read cfg narrowSeed
    (source_memory (names := narrowNames) (source := "vmul_7") (target := "vmul_7") (by decide +kernel)
      (target_memory (names := scaleNames) (source := "vmul_7") (by decide +kernel) scaled))
  let narrowed := relabel narrowNames b.val
  obtain ⟨t, mask, logits, frame⟩ := MaskReuse.execute_mask
    (witnessRest (projectionRest (literalRest cfg))) (sourceBounds maskNames limits)
    (relabel maskNames.symm narrowed) (by decide +kernel) (by decide +kernel)
  have maskRun := mask_code.transfer_trace M limits narrowed t mask.ran mask.safe
  have word := target_memory (names := narrowNames) (source := "vto_copy_14")
    (target := "vto_copy_14") (by decide +kernel) sinkWord
  have executed : Trace M limits (slice 75 19) s (relabel maskNames t) :=
    pin (scaleRun.concat (narrowRun.concat maskRun)) layout
  refine ⟨relabel maskNames t, ?_, ?_, ?_⟩
  · exact Eq.mp (congrArg (fun m => Trace m limits (slice 75 19) s (relabel maskNames t))
      (normalization_backend rest)) executed
  · intro i live
    have read : (relabel maskNames t).mem "vto_copy_14" i = narrowed.mem "vto_copy_14" i :=
      (relabel_mem maskNames t "vto_copy_14" i).trans
        ((frame "vto_copy_14" i (by decide) (by decide)).trans
          (relabel_mem maskNames.symm narrowed "vto_copy_14" i))
    exact read.trans (word i live)
  · exact target_memory (names := maskNames) (source := "vmasked_fill") (by decide +kernel) logits

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceSink
