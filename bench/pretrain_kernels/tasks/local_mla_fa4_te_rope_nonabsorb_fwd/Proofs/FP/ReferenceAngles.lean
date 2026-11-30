import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalAngleRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalTrigRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceAngles

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile
  (backend withSincos)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 14000000
attribute [local irreducible] Transfers

private abbrev rotaryBody :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.Kernels.original.surfaceBody
private abbrev rotaryBounds :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.BufferBounds.bounds

private def ports : List RegionName :=
  ["vto_copy_14", "vdiv", "vpow_1", "vreciprocal", "vmul_7", "vto_copy_16", "vbmm",
    "vcat", "vcos", "vmul_9", "vsin", "vmul_10", "vto_copy_17", "vto_copy_18"]

private theorem capacity (r : RegionName) (found : r ∈ ports) :
    rotaryBounds r = BufferBounds.bounds r := by
  have checked : ports.all (fun p => decide (rotaryBounds p = BufferBounds.bounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r found)

private theorem angle_capacity (M : Algebra Word) :
    Transfers M rotaryBounds BufferBounds.bounds ((rotaryBody.drop 80).take 34) := by
  prove_bound_transfer capacity

private theorem trig_capacity (M : Algebra Word) :
    Transfers M rotaryBounds BufferBounds.bounds ((rotaryBody.drop 114).take 35) := by
  prove_bound_transfer capacity

private theorem partition :
    (rotaryBody.drop 80).take 34 ++ (rotaryBody.drop 114).take 35 =
      (SourceLayout.reference.drop 80).take 69 := by
  rw [← SourceLayout.reference_angles]
  rfl

theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) BufferBounds.bounds ((SourceLayout.reference.drop 80).take 69) s t ∧
      VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalTrigRun.Values t := by
  let profile := withSincos rest
  obtain ⟨u, angles, firstRow⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalAngleRun.execute profile s
  obtain ⟨t, trigonometry, result⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalTrigRun.execute profile u firstRow
  have first : Trace (backend rest) BufferBounds.bounds ((rotaryBody.drop 80).take 34) s u :=
    ⟨angles.ran, VeriTile.Triton.FP.AbsorbCandidateBounds.trace (backend rest) rotaryBounds
      BufferBounds.bounds _ (angle_capacity (backend rest)) s angles.safe⟩
  have next : Trace (backend rest) BufferBounds.bounds ((rotaryBody.drop 114).take 35) u t :=
    ⟨trigonometry.ran, VeriTile.Triton.FP.AbsorbCandidateBounds.trace (backend rest) rotaryBounds
      BufferBounds.bounds _ (trig_capacity (backend rest)) u trigonometry.safe⟩
  exact ⟨t, partition ▸ first.concat next, result⟩

#axiomsClean capacity
#axiomsClean angle_capacity
#axiomsClean trig_capacity
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceAngles
