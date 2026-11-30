import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.MiddleSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateMiddleBounds
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open MiddleSource (candidateNames)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers

private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev renamed := sourceBounds candidateNames WitnessInput.bounds
private abbrev candidateDonor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private def ports : List RegionName :=
  ["candidate_vadd_2", "candidate_vadd_3", "candidate_vadd_4", "candidate_vadd_5", "candidate_vadd_6",
   "candidate_vadd_7", "candidate_vbmm", "candidate_vbmm_1", "candidate_vcat", "candidate_vcat_1",
   "candidate_vgt", "candidate_vmasked_fill_2", "candidate_vmean", "candidate_vmean_1", "candidate_vmm",
   "candidate_vmm_1", "candidate_vmm_2", "candidate_vmm_3", "candidate_vmul_10", "candidate_vmul_11",
   "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16",
   "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_19", "candidate_vmul_7", "candidate_vmul_8",
   "candidate_vmul_9", "candidate_vpow_1", "candidate_vpow_2", "candidate_vrsqrt", "candidate_vrsqrt_1",
   "candidate_vsub", "candidate_vsub_1", "candidate_vsub_2", "candidate_vto_copy", "candidate_vto_copy_1",
   "candidate_vto_copy_16", "candidate_vto_copy_17", "candidate_vto_copy_18", "candidate_vto_copy_19",
   "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22",
   "candidate_vto_copy_23", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "input0"]

private theorem same_capacity (r : RegionName) (listed : r ∈ ports) : limits r = renamed r := by
  have checked : ports.all (fun p => decide (limits p = renamed p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r listed)

private theorem part1 (M : Algebra Word) :
    Transfers M limits renamed ((candidateDonor.drop 80).take 39) := by
  prove_bound_transfer same_capacity

#axiomsClean part1

private theorem part2 (M : Algebra Word) :
    Transfers M limits renamed ((candidateDonor.drop 119).take 42) := by
  prove_bound_transfer same_capacity

#axiomsClean part2

private theorem part3 (M : Algebra Word) :
    Transfers M limits renamed ((candidateDonor.drop 161).take 40) := by
  prove_bound_transfer same_capacity

#axiomsClean part3

private theorem part4 (M : Algebra Word) :
    Transfers M limits renamed ((candidateDonor.drop 201).take 40) := by
  prove_bound_transfer same_capacity

#axiomsClean part4

private theorem part5 (M : Algebra Word) :
    Transfers M limits renamed ((candidateDonor.drop 241).take 38) := by
  prove_bound_transfer same_capacity

#axiomsClean part5

private theorem part6 (M : Algebra Word) :
    Transfers M limits renamed ((candidateDonor.drop 279).take 40) := by
  prove_bound_transfer same_capacity

#axiomsClean part6

private theorem adjacent (body : List ComputeStmt) (offset first next : Nat) :
    (body.drop offset).take first ++ (body.drop (offset + first)).take next =
      (body.drop offset).take (first + next) := by
  simpa only [List.drop_drop, Nat.add_comm first offset] using
    (List.take_add (l := body.drop offset) (i := first) (j := next)).symm

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate ComputeKernel.surfaceBody in
private theorem pieces :
    ((candidateDonor.drop 80).take 39) ++ (((candidateDonor.drop 119).take 42) ++ (((candidateDonor.drop 161).take 40) ++ (((candidateDonor.drop 201).take 40) ++ (((candidateDonor.drop 241).take 38) ++ (((candidateDonor.drop 279).take 40)))))) = ((candidateDonor.drop 80).take 239) := by
  rw [show ((candidateDonor.drop 241).take 38) ++ ((candidateDonor.drop 279).take 40) =
        ((candidateDonor.drop 241).take 78) from adjacent candidateDonor 241 38 40,
    show ((candidateDonor.drop 201).take 40) ++ ((candidateDonor.drop 241).take 78) =
        ((candidateDonor.drop 201).take 118) from adjacent candidateDonor 201 40 78,
    show ((candidateDonor.drop 161).take 40) ++ ((candidateDonor.drop 201).take 118) =
        ((candidateDonor.drop 161).take 158) from adjacent candidateDonor 161 40 118,
    show ((candidateDonor.drop 119).take 42) ++ ((candidateDonor.drop 161).take 158) =
        ((candidateDonor.drop 119).take 200) from adjacent candidateDonor 119 42 158,
    show ((candidateDonor.drop 80).take 39) ++ ((candidateDonor.drop 119).take 200) =
        ((candidateDonor.drop 80).take 239) from adjacent candidateDonor 80 39 200]

theorem safe (M : Algebra Word) (s : State Word)
    (known : Safety.traceSafeList M limits ((candidateDonor.drop 80).take 239) s) :
    Safety.traceSafeList M renamed ((candidateDonor.drop 80).take 239) s := by
  apply trace M limits renamed _ ?_ s known
  rw [← pieces]
  exact append (part1 M) (append (part2 M) (append (part3 M) (append (part4 M) (append (part5 M) (part6 M)))))

#axiomsClean safe

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateMiddleBounds
