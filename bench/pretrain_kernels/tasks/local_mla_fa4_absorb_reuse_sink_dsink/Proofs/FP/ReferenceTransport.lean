import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Words

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.ReferenceTransport

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 18000000
attribute [local irreducible] Transfers

abbrev original := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.SourceLayout.original
abbrev oldBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds

private abbrev io := IO.FP.io Word

private def capacities : List (RegionName × Nat) :=
  (io.inputs ++ io.outputs ++ io.scratch).map (fun c => (c.buf, c.shape.headD 0))

def bounds (region : RegionName) : Nat :=
  if region ∈ io.buffers then (capacities.lookup region).getD 0 else 0

theorem original_source : original = Kernels.original.surfaceBody := rfl

private def ports : List RegionName :=
  ["input0",
   "input1",
   "out",
   "parameter0",
   "parameter1",
   "parameter2",
   "parameter3",
   "parameter4",
   "parameter5",
   "parameter6",
   "parameter7",
   "vadd",
   "vadd_1",
   "vadd_2",
   "vadd_3",
   "vadd_4",
   "vadd_5",
   "vadd_6",
   "vbmm",
   "vbmm_2",
   "vcat",
   "vcat_1",
   "vcat_2",
   "vcat_3",
   "vcat_4",
   "vmasked_fill",
   "vmean",
   "vmean_1",
   "vmm",
   "vmm_1",
   "vmm_2",
   "vmm_3",
   "vmm_5",
   "vmul",
   "vmul_1",
   "vmul_10",
   "vmul_11",
   "vmul_12",
   "vmul_13",
   "vmul_14",
   "vmul_15",
   "vmul_16",
   "vmul_17",
   "vmul_18",
   "vmul_19",
   "vmul_2",
   "vmul_20",
   "vmul_3",
   "vmul_4",
   "vmul_5",
   "vmul_6",
   "vmul_7",
   "vmul_8",
   "vmul_9",
   "vpow_1",
   "vpow_2",
   "vrsqrt",
   "vrsqrt_1",
   "vslice_backward",
   "vsoftmax",
   "vsoftmax_backward_data",
   "vsub",
   "vsub_1",
   "vsum_1",
   "vto_copy",
   "vto_copy_1",
   "vto_copy_18",
   "vto_copy_19",
   "vto_copy_2",
   "vto_copy_20",
   "vto_copy_21",
   "vto_copy_22",
   "vto_copy_23",
   "vto_copy_25",
   "vto_copy_26",
   "vto_copy_3",
   "vto_copy_4",
   "vto_copy_5",
   "vto_copy_6",
   "vtriu"]

private theorem same_capacity (r : RegionName) (used : r ∈ ports) : oldBounds r = bounds r := by
  have listed : ports.all (fun p => decide (oldBounds p = bounds p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp listed r used)

private theorem segment0 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 0).take 30) := by
  prove_bound_transfer same_capacity

#axiomsClean segment0

private theorem segment1 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 30).take 30) := by
  prove_bound_transfer same_capacity

#axiomsClean segment1

private theorem segment2 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 60).take 29) := by
  prove_bound_transfer same_capacity

#axiomsClean segment2

private theorem segment3 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 89).take 34) := by
  prove_bound_transfer same_capacity

#axiomsClean segment3

private theorem segment4 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 123).take 33) := by
  prove_bound_transfer same_capacity

#axiomsClean segment4

private theorem segment5 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 156).take 34) := by
  prove_bound_transfer same_capacity

#axiomsClean segment5

private theorem segment6 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 190).take 33) := by
  prove_bound_transfer same_capacity

#axiomsClean segment6

private theorem segment7 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 223).take 30) := by
  prove_bound_transfer same_capacity

#axiomsClean segment7

private theorem segment8 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 253).take 30) := by
  prove_bound_transfer same_capacity

#axiomsClean segment8

private theorem segment9 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 283).take 29) := by
  prove_bound_transfer same_capacity

#axiomsClean segment9

private theorem segment10 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 312).take 38) := by
  prove_bound_transfer same_capacity

#axiomsClean segment10

private theorem segment11 (M : Algebra Word) : Transfers M oldBounds bounds ((original.drop 350).take 25) := by
  prove_bound_transfer same_capacity

#axiomsClean segment11

private theorem partition : ((original.drop 0).take 30) ++
      (((original.drop 30).take 30) ++
      (((original.drop 60).take 29) ++
      (((original.drop 89).take 34) ++
      (((original.drop 123).take 33) ++
      (((original.drop 156).take 34) ++
      (((original.drop 190).take 33) ++
      (((original.drop 223).take 30) ++
      (((original.drop 253).take 30) ++
      (((original.drop 283).take 29) ++
      (((original.drop 312).take 38) ++
      (((original.drop 350).take 25)))))))))))) = original := rfl

private theorem transfer_bounds (M : Algebra Word) : Transfers M oldBounds bounds original := by
  rw [← partition]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment0 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment1 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment2 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment3 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment4 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment5 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment6 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment7 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment8 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment9 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (segment10 M)
    (segment11 M)))))))))))

theorem transport (M : Algebra Word) (s t : State Word)
    (execution : Trace M oldBounds original s t) :
    Trace M bounds Kernels.original.surfaceBody s t := by
  have changed : Trace M bounds original s t :=
    ⟨execution.ran, trace M oldBounds bounds original (transfer_bounds M) s execution.safe⟩
  exact original_source ▸ changed

#axiomsClean original_source
#axiomsClean same_capacity
#axiomsClean partition
#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.ReferenceTransport
