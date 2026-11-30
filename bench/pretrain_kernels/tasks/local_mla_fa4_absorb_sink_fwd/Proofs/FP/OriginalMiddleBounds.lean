import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.MiddleSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.OriginalMiddleBounds
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open MiddleSource (originalNames)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers

private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev renamed := sourceBounds originalNames WitnessInput.bounds
private abbrev originalDonor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody

private def ports : List RegionName :=
  ["input0", "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vcat", "vcat_1", "vmasked_fill", "vmean", "vmean_1",
   "vmm", "vmm_1", "vmm_2", "vmm_3", "vmul_10", "vmul_11", "vmul_12", "vmul_13", "vmul_14", "vmul_15",
   "vmul_16", "vmul_17", "vmul_18", "vmul_7", "vmul_8", "vmul_9", "vpow_1", "vpow_2", "vrsqrt", "vrsqrt_1",
   "vsub", "vsub_1", "vto_copy", "vto_copy_1", "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_19",
   "vto_copy_2", "vto_copy_3", "vto_copy_4", "vto_copy_5", "vtriu"]

private theorem same_capacity (r : RegionName) (listed : r ∈ ports) : limits r = renamed r := by
  have checked : ports.all (fun p => decide (limits p = renamed p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r listed)

private theorem part1 (M : Algebra Word) :
    Transfers M limits renamed ((originalDonor.drop 80).take 38) := by
  prove_bound_transfer same_capacity

#axiomsClean part1

private theorem part2 (M : Algebra Word) :
    Transfers M limits renamed ((originalDonor.drop 118).take 41) := by
  prove_bound_transfer same_capacity

#axiomsClean part2

private theorem part3 (M : Algebra Word) :
    Transfers M limits renamed ((originalDonor.drop 159).take 36) := by
  prove_bound_transfer same_capacity

#axiomsClean part3

private theorem part4 (M : Algebra Word) :
    Transfers M limits renamed ((originalDonor.drop 195).take 38) := by
  prove_bound_transfer same_capacity

#axiomsClean part4

private theorem part5 (M : Algebra Word) :
    Transfers M limits renamed ((originalDonor.drop 233).take 40) := by
  prove_bound_transfer same_capacity

#axiomsClean part5

private theorem adjacent (body : List ComputeStmt) (offset first next : Nat) :
    (body.drop offset).take first ++ (body.drop (offset + first)).take next =
      (body.drop offset).take (first + next) := by
  simpa only [List.drop_drop, Nat.add_comm first offset] using
    (List.take_add (l := body.drop offset) (i := first) (j := next)).symm

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original ComputeKernel.surfaceBody in
private theorem pieces :
    ((originalDonor.drop 80).take 38) ++ (((originalDonor.drop 118).take 41) ++ (((originalDonor.drop 159).take 36) ++ (((originalDonor.drop 195).take 38) ++ (((originalDonor.drop 233).take 40))))) = ((originalDonor.drop 80).take 193) := by
  rw [show ((originalDonor.drop 195).take 38) ++ ((originalDonor.drop 233).take 40) =
        ((originalDonor.drop 195).take 78) from adjacent originalDonor 195 38 40,
    show ((originalDonor.drop 159).take 36) ++ ((originalDonor.drop 195).take 78) =
        ((originalDonor.drop 159).take 114) from adjacent originalDonor 159 36 78,
    show ((originalDonor.drop 118).take 41) ++ ((originalDonor.drop 159).take 114) =
        ((originalDonor.drop 118).take 155) from adjacent originalDonor 118 41 114,
    show ((originalDonor.drop 80).take 38) ++ ((originalDonor.drop 118).take 155) =
        ((originalDonor.drop 80).take 193) from adjacent originalDonor 80 38 155]

theorem safe (M : Algebra Word) (s : State Word)
    (known : Safety.traceSafeList M limits ((originalDonor.drop 80).take 193) s) :
    Safety.traceSafeList M renamed ((originalDonor.drop 80).take 193) s := by
  apply trace M limits renamed _ ?_ s known
  rw [← pieces]
  exact append (part1 M) (append (part2 M) (append (part3 M) (append (part4 M) (part5 M))))

#axiomsClean safe

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.OriginalMiddleBounds
