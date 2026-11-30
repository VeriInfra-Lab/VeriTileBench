import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceAnglesRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceMaskRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceGuard

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf oldCausalWord)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
attribute [local irreducible] Transfers

private abbrev bounds := BufferBounds.bounds
private abbrev oldBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev oldCode := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.referenceBody

private def ports : List RegionName :=
  ["vadd_2", "vbmm", "vbitwise_and", "vcat", "vcat_1", "vcat_3", "vcos", "vcumsum_1",
   "vdiv", "veq", "vmul_7", "vmul_9", "vmul_10", "vne", "vpow_1", "vreciprocal",
   "vsin", "vsub", "vsub_1", "vto_copy_14", "vto_copy_16", "vto_copy_17", "vto_copy_18",
   "vtril", "vwhere"]

private theorem capacity (region : RegionName) (h : region ∈ ports) : oldBounds region = bounds region := by
  have checked : ports.all (fun p => decide (oldBounds p = bounds p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked region h)

private theorem angles_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldBounds bounds ((oldCode shifted).drop 80 |>.take 47) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem trig_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldBounds bounds ((oldCode shifted).drop 127 |>.take 30) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem mask_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldBounds bounds ((oldCode shifted).drop 157 |>.take 38) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem partition (shifted : Bool) :
    ((oldCode shifted).drop 80).take 47 ++
      (((oldCode shifted).drop 127).take 30 ++ ((oldCode shifted).drop 157).take 38) =
      ((SourceLayout.referenceBody shifted).drop 80).take 115 := by
  cases shifted <;> rfl

abbrev cosine (shifted : Bool) (i : Nat) :=
  FP.cast .bf16 .ieeeValue (TrigonometricProfile.cosine (ReferenceAnglesRun.firstRow shifted i))

abbrev sine (shifted : Bool) (i : Nat) :=
  FP.cast .bf16 .ieeeValue (TrigonometricProfile.sine (ReferenceAnglesRun.firstRow shifted i))

structure Result (shifted : Bool) (s : State Word) : Prop where
  cosine : MemoryAs s "vto_copy_17" 32 (fun i => bf (ReferenceGuard.cosine shifted i))
  sine : MemoryAs s "vto_copy_18" 32 (fun i => bf (ReferenceGuard.sine shifted i))
  mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))

theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word) :
    ∃ t, Trace (TrigonometricProfile.backend rest) bounds
      ((SourceLayout.referenceBody shifted).drop 80 |>.take 115) s t ∧ Result shifted t := by
  let M := TrigonometricProfile.backend rest
  obtain ⟨a, ra, table⟩ := ReferenceAnglesRun.execute rest shifted s
  obtain ⟨b, rb, cosines, sines⟩ := ReferenceTrigonometry.execute rest shifted a table
  obtain ⟨t, rt, mask⟩ := ReferenceMaskRun.execute rest shifted b
  have sa := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds bounds _
    (angles_capacity shifted) s ra.safe
  have sb := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds bounds _
    (trig_capacity shifted) a rb.safe
  have st := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds bounds _
    (mask_capacity shifted) b rt.safe
  have traced : Trace M bounds _ s a := ⟨ra.ran, sa⟩
  have rotations : Trace M bounds _ a b := ⟨rb.ran, sb⟩
  have masked : Trace M bounds _ b t := ⟨rt.ran, st⟩
  refine ⟨t, pin (traced.concat (rotations.concat masked)) (partition shifted),
    ⟨?_, ?_, mask⟩⟩
  · intro i fits
    have stable : (((oldCode shifted).drop 157).take 38).all (avoids "vto_copy_17") = Bool.true := by
      cases shifted <;> decide +kernel
    exact (preserved M "vto_copy_17" i _ stable b t rt.ran).trans (cosines i (by omega))
  · intro i fits
    have stable : (((oldCode shifted).drop 157).take 38).all (avoids "vto_copy_18") = Bool.true := by
      cases shifted <;> decide +kernel
    exact (preserved M "vto_copy_18" i _ stable b t rt.ran).trans (sines i (by omega))

#axiomsClean capacity
#axiomsClean angles_capacity
#axiomsClean trig_capacity
#axiomsClean mask_capacity
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceGuard
