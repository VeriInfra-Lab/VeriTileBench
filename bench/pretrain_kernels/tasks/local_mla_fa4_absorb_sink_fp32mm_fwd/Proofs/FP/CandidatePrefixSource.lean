import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.CandidatePrefixSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
attribute [local irreducible] Transfers

private abbrev source := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.Kernels.candidate.surfaceBody
private abbrev target := Kernels.candidate.surfaceBody
private abbrev sourceBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.WitnessInput.bounds
private abbrev targetBounds := WitnessInput.bounds

private def ports : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vadd_2", "candidate_vadd_3", "candidate_vadd_4",
   "candidate_vadd_5", "candidate_vadd_6", "candidate_vadd_7", "candidate_vadd_8", "candidate_vadd_9",
   "candidate_vbitwise_and", "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2", "candidate_vcat",
   "candidate_vcat_1", "candidate_vcat_2", "candidate_vcat_3", "candidate_vexp", "candidate_vgt",
   "candidate_vgt_1", "candidate_visneginf", "candidate_visneginf_1", "candidate_vlogaddexp",
   "candidate_vlogsumexp", "candidate_vlogsumexp_1", "candidate_vmasked_fill_2",
   "candidate_vmasked_fill_3", "candidate_vmean", "candidate_vmean_1", "candidate_vmm", "candidate_vmm_1",
   "candidate_vmm_2", "candidate_vmm_3", "candidate_vmm_4", "candidate_vmm_5", "candidate_vmm_6",
   "candidate_vmul", "candidate_vmul_1", "candidate_vmul_10", "candidate_vmul_11", "candidate_vmul_12",
   "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16",
   "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_19", "candidate_vmul_2", "candidate_vmul_20",
   "candidate_vmul_21", "candidate_vmul_22", "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5",
   "candidate_vmul_6", "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9", "candidate_vpow_1",
   "candidate_vpow_2", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vsoftmax",
   "candidate_vsoftmax_1", "candidate_vsub", "candidate_vsub_1", "candidate_vsub_2", "candidate_vsub_3",
   "candidate_vsub_4", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_14",
   "candidate_vto_copy_18", "candidate_vto_copy_19", "candidate_vto_copy_2", "candidate_vto_copy_20",
   "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24",
   "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28",
   "candidate_vto_copy_29", "candidate_vto_copy_3", "candidate_vto_copy_30", "candidate_vto_copy_31",
   "candidate_vto_copy_32", "candidate_vto_copy_33", "candidate_vto_copy_4", "candidate_vto_copy_5",
   "candidate_vto_copy_6", "candidate_vwhere", "input0", "parameter0", "parameter1", "parameter2",
   "parameter3", "parameter4", "parameter5", "parameter6", "parameter7"]

private theorem same_bound (region : RegionName) (member : region ∈ ports) :
    sourceBounds region = targetBounds region := by
  have checked : ports.all (fun p => decide (sourceBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked region member)

private theorem exact_source : (source.take 515) = (target.take 515) := rfl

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
    Transfers M sourceBounds targetBounds ((source.drop 320).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part10

private theorem part11 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 352).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part11

private theorem part12 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 384).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part12

private theorem part13 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 416).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part13

private theorem part14 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 448).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part14

private theorem part15 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 480).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part15

private theorem part16 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 512).take 3) := by
  prove_bound_transfer same_bound

#axiomsClean part16

private theorem partition : ((source.drop 0).take 32) ++ (((source.drop 32).take 32) ++ (((source.drop 64).take 32) ++ (((source.drop 96).take 32) ++ (((source.drop 128).take 32) ++ (((source.drop 160).take 32) ++ (((source.drop 192).take 32) ++ (((source.drop 224).take 32) ++ (((source.drop 256).take 32) ++ (((source.drop 288).take 32) ++ (((source.drop 320).take 32) ++ (((source.drop 352).take 32) ++ (((source.drop 384).take 32) ++ (((source.drop 416).take 32) ++ (((source.drop 448).take 32) ++ (((source.drop 480).take 32) ++ (((source.drop 512).take 3))))))))))))))))) = (source.take 515) := rfl

/-- Transport the trace across the exact typed statement list and its declared buffer bounds. -/
theorem transfer (M : Algebra Word) {initial finished : State Word}
    (checked : Trace M sourceBounds (source.take 515) initial finished) :
    Trace M targetBounds (target.take 515) initial finished := by
  have portSafety : Transfers M sourceBounds targetBounds (source.take 515) := by
    rw [← partition]
    exact append (part0 M) (append (part1 M) (append (part2 M) (append (part3 M) (append (part4 M) (append (part5 M) (append (part6 M) (append (part7 M) (append (part8 M) (append (part9 M) (append (part10 M) (append (part11 M) (append (part12 M) (append (part13 M) (append (part14 M) (append (part15 M) (part16 M))))))))))))))))
  have safe := trace M sourceBounds targetBounds (source.take 515) portSafety initial checked.safe
  rw [← exact_source]
  exact ⟨checked.ran, safe⟩

#axiomsClean transfer

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.CandidatePrefixSource
