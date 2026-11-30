import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.ReferenceTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MaskReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.ReferenceSink

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf oldCausalWord witnessRest read_fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend normalization_backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation
  (model literalRest scale narrow runScale runNarrow scale_safe narrow_safe scaled_sink)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private abbrev bounds := WitnessInput.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private def maskNames : Renaming :=
  Renaming.registerOnly
    ((List.formPerm (["r17_z", "r19_z", "r18_z"] : List RegName)).trans
      (List.formPerm (["r17_value", "r19_value", "r18_value"] : List RegName)))

private def narrowNames : Renaming :=
  Renaming.registerOnly
    ((Equiv.swap "r17_z" "r19_z").trans (Equiv.swap "r17_value" "r19_value"))

private theorem scale_source : (scale 8 "vmul_7").surfaceBody = slice 80 5 := rfl

private theorem mask_source :
    ProgramCorrespondence maskNames ((donor.drop 90).take 9) (slice 85 9) := by
  prove_register_correspondence

private theorem narrow_source :
    ProgramCorrespondence narrowNames (narrow 8 "vmul_7" "vto_copy_18").surfaceBody (slice 94 5) := by
  prove_register_correspondence

private theorem layout : slice 80 5 ++ (slice 85 9 ++ slice 94 5) = slice 80 19 := rfl

private theorem scale_frame : (slice 85 9).all (avoids "vmul_7") = Bool.true := by decide +kernel

private theorem mask_frame : (slice 94 5).all (avoids "vmasked_fill") = Bool.true := by decide +kernel

private theorem readback (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "vmul_7" 8 (fun _ => fp negativeInfinity)) :
    MemoryAs (runNarrow (model rest) 8 "vmul_7" "vto_copy_18" s).val "vto_copy_18" 8
      (fun _ => bf SinkLogits.negativeInf16) := by
  intro i live
  simp only [runNarrow]
  rw [dense_at 8 "vto_copy_18"
      (fun j : TileIndex [8] => Cell.mk .bf16
        ((model rest).cast none .real .bf16 ((model rest).fp32Load ((s.mem "vmul_7" j.1.val).read .real))))
      _ i live, input i live, read_fp]
  exact congrArg bf (by decide +kernel : FP.cast .bf16 .ieeeValue negativeInfinity = SinkLogits.negativeInf16)

attribute [local irreducible] runScale runNarrow relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) bounds (slice 80 19) s t ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  let configured := withBf16Sums rest
  let M := model configured
  let a := runScale M 8 "vmul_7" s
  have scaleRun : Trace M bounds (slice 80 5) s a.val :=
    pin ⟨a.property, scale_safe M 8 "vmul_7" s bounds (by decide +kernel) (by decide +kernel)⟩ scale_source
  let seed := relabel maskNames.symm a.val
  let b := sourceBounds maskNames bounds
  obtain ⟨u, maskDonor, oldMask, _⟩ := MaskReuse.execute_mask
    (witnessRest (projectionRest (literalRest configured))) b seed (by decide +kernel) (by decide +kernel)
  have maskRun : Trace M bounds (slice 85 9) a.val (relabel maskNames u) :=
    mask_source.transfer_trace M bounds a.val u maskDonor.ran maskDonor.safe
  have scaled : MemoryAs (relabel maskNames u) "vmul_7" 8 (fun _ => fp negativeInfinity) :=
    fun i live => (preserved M "vmul_7" i _ scale_frame a.val _ maskRun.ran).trans
      (scaled_sink configured 8 "vmul_7" s i live (sink i live))
  let narrowSeed := relabel narrowNames.symm (relabel maskNames u)
  let c := runNarrow M 8 "vmul_7" "vto_copy_18" narrowSeed
  have checked : Trace M (sourceBounds narrowNames bounds) (narrow 8 "vmul_7" "vto_copy_18").surfaceBody
      narrowSeed c.val :=
    ⟨c.property, narrow_safe M 8 "vmul_7" "vto_copy_18" narrowSeed _ (by decide +kernel) (by decide +kernel)⟩
  have narrowRun : Trace M bounds (slice 94 5) (relabel maskNames u) (relabel narrowNames c.val) :=
    narrow_source.transfer_trace M bounds _ c.val checked.ran checked.safe
  have word := readback configured narrowSeed
    (source_memory (names := narrowNames) (source := "vmul_7") (by decide +kernel) scaled)
  have maskAt94 : MemoryAs (relabel maskNames u) "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) :=
    target_memory (names := maskNames) (by decide +kernel) oldMask
  have ran : Trace (model (withBf16Sums rest)) bounds (slice 80 19) s (relabel narrowNames c.val) :=
    pin (scaleRun.concat (maskRun.concat narrowRun)) layout
  exact ⟨relabel narrowNames c.val, normalization_backend rest ▸ ran,
    target_memory (names := narrowNames) (by decide +kernel) word, fun i live =>
      (preserved M "vmasked_fill" i _ mask_frame _ _ narrowRun.ran).trans (maskAt94 i live)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.ReferenceSink
