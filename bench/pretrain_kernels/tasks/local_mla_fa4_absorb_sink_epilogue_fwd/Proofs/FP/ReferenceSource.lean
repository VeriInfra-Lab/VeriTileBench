import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ReferenceSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
attribute [local irreducible] Transfers

private abbrev source := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody
private abbrev sourceBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.WitnessInput.bounds
private abbrev targetBounds := WitnessInput.bounds

private def ports : List RegionName :=
  ["input0", "out", "parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5",
   "parameter6", "parameter7", "vadd", "vadd_1", "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vadd_6", "vbmm",
   "vbmm_1", "vcat", "vcat_1", "vcat_2", "vcat_3", "vcat_4", "vmasked_fill", "vmean", "vmean_1", "vmm",
   "vmm_1", "vmm_2", "vmm_3", "vmm_4", "vmul", "vmul_1", "vmul_10", "vmul_11", "vmul_12", "vmul_13",
   "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_2", "vmul_20", "vmul_3",
   "vmul_4", "vmul_5", "vmul_6", "vmul_7", "vmul_8", "vmul_9", "vpow_1", "vpow_2", "vrsqrt", "vrsqrt_1",
   "vsoftmax", "vsub", "vsub_1", "vto_copy", "vto_copy_1", "vto_copy_14", "vto_copy_18", "vto_copy_19",
   "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_3", "vto_copy_4",
   "vto_copy_5", "vto_copy_6", "vtriu"]

private theorem same_bound (region : RegionName) (member : region ∈ ports) :
    sourceBounds region = targetBounds region := by
  have checked : ports.all (fun p => decide (sourceBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked region member)

private theorem exact_source : source = target := rfl

private theorem part0 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 0).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part0

private theorem part1 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 32).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part1

private theorem part2 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 64).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part2

private theorem part3 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 96).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part3

private theorem part4 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 128).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part4

private theorem part5 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 160).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part5

private theorem part6 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 192).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part6

private theorem part7 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 224).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part7

private theorem part8 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 256).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part8

private theorem part9 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 288).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part9

private theorem part10 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 320).take 29) := by
  prove_bound_transfer same_bound

#axiomsClean part10

private theorem partition : ((source.drop 0).take 32) ++ (((source.drop 32).take 32) ++ (((source.drop 64).take 32) ++ (((source.drop 96).take 32) ++ (((source.drop 128).take 32) ++ (((source.drop 160).take 32) ++ (((source.drop 192).take 32) ++ (((source.drop 224).take 32) ++ (((source.drop 256).take 32) ++ (((source.drop 288).take 32) ++ (((source.drop 320).take 29))))))))))) = source := rfl

/-- Transport the trace across the exact typed statement list and its declared buffer bounds. -/
theorem transfer (M : Algebra Word) {initial finished : State Word}
    (checked : Trace M sourceBounds source initial finished) :
    Trace M targetBounds target initial finished := by
  have portSafety : Transfers M sourceBounds targetBounds source := by
    rw [← partition]
    exact append (part0 M) (append (part1 M) (append (part2 M) (append (part3 M) (append (part4 M) (append (part5 M) (append (part6 M) (append (part7 M) (append (part8 M) (append (part9 M) (part10 M))))))))))
  have safe := trace M sourceBounds targetBounds source portSafety initial checked.safe
  rw [← exact_source]
  exact ⟨checked.ran, safe⟩

#axiomsClean transfer

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ReferenceSource
