import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalMask
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkLogits

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.SinkPreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp read_fp MemoryAs oldCausalWord)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation
  (scale narrow runScale runNarrow scale_safe narrow_safe scaled_sink trace_and_readback)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev limits :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev original := SourceLayout.original
private abbrev candidate := SourceLayout.candidate
private abbrev oldMask :=
  (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 80).take 9

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd

abbrev backend (rest : Algebra Word) := Model.backend (withBf16Sums rest)

private def maskRegisters : List (RegName × RegName) :=
  [("r17_z", "r18_z"), ("r16_z", "r17_z"), ("r17_value", "r18_value"), ("r16_value", "r17_value")]

private def maskNames : Renaming :=
  ⟨maskRegisters.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _), Equiv.refl _⟩

private def narrowNames : Renaming :=
  ⟨(Equiv.swap ("r17_z" : RegName) "r19_z").trans (Equiv.swap "r17_value" "r19_value"), Equiv.refl _⟩

private theorem mask_source : ProgramCorrespondence maskNames oldMask ((original.drop 85).take 9) := by
  prove_reduction_correspondence

private theorem narrow_source :
    ProgramCorrespondence narrowNames (narrow 8 "vmul_7" "vto_copy_18").surfaceBody
      ((original.drop 94).take 5) := by
  prove_reduction_correspondence

private theorem mask_capacity (r : RegionName) (used : r ∈ (["vtriu", "vmasked_fill"] : List RegionName)) :
    ProjectionPrelude.bounds r = sourceBounds maskNames limits r := by
  have checked : (["vtriu", "vmasked_fill"] : List RegionName).all
      (fun p => decide (ProjectionPrelude.bounds p = sourceBounds maskNames limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem mask_transfer (M : Algebra Word) :
    Transfers M ProjectionPrelude.bounds (sourceBounds maskNames limits) oldMask := by
  prove_bound_transfer mask_capacity

private theorem scale_source :
    (scale 8 "vmul_7").surfaceBody = (original.drop 80).take 5 := rfl

private theorem candidate_source :
    (scale 8 "candidate_vmul_7").surfaceBody ++
      (narrow 8 "candidate_vmul_7" "candidate_vto_copy_18").surfaceBody = (candidate.drop 80).take 10 := rfl

private theorem original_partition :
    (original.drop 80).take 5 ++ ((original.drop 85).take 9 ++ (original.drop 94).take 5) =
      (original.drop 80).take 19 := rfl

#axiomsClean mask_source
#axiomsClean narrow_source
#axiomsClean mask_capacity
#axiomsClean mask_transfer
#axiomsClean scale_source
#axiomsClean candidate_source
#axiomsClean original_partition

attribute [local irreducible] runScale runNarrow relabel in
theorem execute_original (rest : Algebra Word) (s : State Word)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) limits ((original.drop 80).take 19) s t ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  let p := withKeyWidth (withBf16Sums rest)
  let M := VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model p
  have agrees : M = backend rest := Model.sink_model (withBf16Sums rest)
  let a := (runScale M 8 "vmul_7" s).val
  have rawScale : Trace M limits (scale 8 "vmul_7").surfaceBody s a :=
    ⟨(runScale M 8 "vmul_7" s).property, scale_safe M 8 "vmul_7" s limits (by decide +kernel) (by decide +kernel)⟩
  have scaleTrace : Trace M limits ((original.drop 80).take 5) s a :=
    scale_source ▸ rawScale
  rw [agrees] at scaleTrace
  obtain ⟨m, donor, maskCells, _⟩ := OriginalMask.execute (Model.before_key_width (withBf16Sums rest))
    (relabel maskNames.symm a)
  obtain ⟨maskRun, maskSafe⟩ := mask_source.transfer (backend rest) limits a m donor.ran
    (trace (backend rest) ProjectionPrelude.bounds (sourceBounds maskNames limits) _
      (mask_transfer (backend rest)) _ donor.safe)
  let b := relabel maskNames m
  have maskTrace : Trace (backend rest) limits ((original.drop 85).take 9) a b := ⟨maskRun, maskSafe⟩
  have scaled : MemoryAs b "vmul_7" 8 (fun _ => fp negativeInfinity) := by
    intro i inside
    exact (preserved (backend rest) "vmul_7" i _ (by decide +kernel) a b maskTrace.ran).trans
      (scaled_sink p 8 "vmul_7" s i inside (sink i inside))
  let input := relabel narrowNames.symm b
  let changed := runNarrow M 8 "vmul_7" "vto_copy_18" input
  have narrowTrace : Trace M (sourceBounds narrowNames limits)
      (narrow 8 "vmul_7" "vto_copy_18").surfaceBody input changed.val :=
    ⟨changed.property, narrow_safe M 8 "vmul_7" "vto_copy_18" input
      (sourceBounds narrowNames limits) (by decide +kernel) (by decide +kernel)⟩
  have narrowBackend : Trace (backend rest) (sourceBounds narrowNames limits)
      (narrow 8 "vmul_7" "vto_copy_18").surfaceBody input changed.val :=
    Eq.mp (congrArg (fun algebra => Trace algebra (sourceBounds narrowNames limits)
      (narrow 8 "vmul_7" "vto_copy_18").surfaceBody input changed.val) agrees) narrowTrace
  obtain ⟨ran, safe⟩ :=
    narrow_source.transfer (backend rest) limits b changed.val narrowBackend.ran narrowBackend.safe
  let t := relabel narrowNames changed.val
  have narrowRun : Trace (backend rest) limits ((original.drop 94).take 5) b t := ⟨ran, safe⟩
  have prior : MemoryAs input "vmul_7" 8 (fun _ => fp negativeInfinity) :=
    source_memory (names := narrowNames) rfl scaled
  have word : MemoryAs changed.val "vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16) := by
    intro i inside
    change (runNarrow M 8 "vmul_7" "vto_copy_18" input).val.mem "vto_copy_18" i = _
    -- Unfold only this readback, keeping the trace witnesses opaque outside it.
    rw [show (runNarrow M 8 "vmul_7" "vto_copy_18" input).val.mem "vto_copy_18" i =
      Cell.mk .bf16 (M.cast none .real .bf16 (M.fp32Load ((input.mem "vmul_7" i).read .real))) by
      simp only [runNarrow]
      rw [VeriTile.Triton.FP.PointwiseScratch.dense_at 8 "vto_copy_18"
        (fun j : TileIndex [8] =>
          Cell.mk .bf16 (M.cast none .real .bf16 (M.fp32Load ((input.mem "vmul_7" j.1.val).read .real))))
        _ i inside]]
    rw [prior i inside, read_fp]
    exact congrArg bf (by decide +kernel : FP.cast .bf16 .ieeeValue negativeInfinity = SinkLogits.negativeInf16)
  refine ⟨t, original_partition ▸ scaleTrace.concat (maskTrace.concat narrowRun),
    target_memory (names := narrowNames) rfl word, ?_⟩
  have words : MemoryAs b "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) :=
    target_memory (names := maskNames) rfl maskCells
  exact fun i inside =>
    (preserved (backend rest) "vmasked_fill" i _ (by decide +kernel) b t narrowRun.ran).trans (words i inside)

theorem execute_candidate (rest : Algebra Word) (s : State Word)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) limits ((candidate.drop 80).take 10) s t ∧
      MemoryAs t "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16) := by
  obtain ⟨t, ran, word, _⟩ := trace_and_readback (withKeyWidth (withBf16Sums rest)) limits
    "candidate_vmul_7" "candidate_vto_copy_18" s (by decide +kernel) (by decide +kernel) (by decide +kernel) sink
  rw [Model.sink_model] at ran
  exact ⟨t, candidate_source ▸ ran, word⟩

#axiomsClean execute_original
#axiomsClean execute_candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.SinkPreparation

