import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.ReferenceTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateScoreBounds

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 19000000
attribute [local irreducible] Transfers

private abbrev former := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.WitnessInput.bounds
private abbrev source := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev limits := ReferenceTransport.bounds
private abbrev target := Kernels.candidate.surfaceBody

private def firstPorts : List RegionName :=
  ["candidate_vadd",
   "candidate_vadd_1",
   "candidate_vadd_2",
   "candidate_vadd_3",
   "candidate_vadd_4",
   "candidate_vadd_5",
   "candidate_vadd_6",
   "candidate_vadd_7",
   "candidate_vbmm",
   "candidate_vbmm_1",
   "candidate_vcat",
   "candidate_vcat_1",
   "candidate_vmean",
   "candidate_vmean_1",
   "candidate_vmm",
   "candidate_vmm_1",
   "candidate_vmm_2",
   "candidate_vmm_3",
   "candidate_vmul",
   "candidate_vmul_1",
   "candidate_vmul_10",
   "candidate_vmul_11",
   "candidate_vmul_12",
   "candidate_vmul_13",
   "candidate_vmul_14",
   "candidate_vmul_15",
   "candidate_vmul_16",
   "candidate_vmul_17",
   "candidate_vmul_18",
   "candidate_vmul_19",
   "candidate_vmul_2",
   "candidate_vmul_20",
   "candidate_vmul_3",
   "candidate_vmul_4",
   "candidate_vmul_5",
   "candidate_vmul_6",
   "candidate_vmul_7",
   "candidate_vmul_8",
   "candidate_vmul_9",
   "candidate_vpow_1",
   "candidate_vpow_2",
   "candidate_vrsqrt",
   "candidate_vrsqrt_1",
   "candidate_vsub",
   "candidate_vsub_1",
   "candidate_vsub_2",
   "candidate_vto_copy",
   "candidate_vto_copy_1",
   "candidate_vto_copy_14",
   "candidate_vto_copy_18",
   "candidate_vto_copy_19",
   "candidate_vto_copy_2",
   "candidate_vto_copy_20",
   "candidate_vto_copy_21",
   "candidate_vto_copy_22",
   "candidate_vto_copy_23",
   "candidate_vto_copy_24",
   "candidate_vto_copy_25",
   "candidate_vto_copy_3",
   "candidate_vto_copy_4",
   "candidate_vto_copy_5",
   "candidate_vto_copy_6",
   "input0",
   "parameter0",
   "parameter1",
   "parameter2",
   "parameter3",
   "parameter4",
   "parameter5",
   "parameter6",
   "parameter7"]

private theorem first_capacity (r : RegionName) (used : r ∈ firstPorts) :
    former r = sourceBounds CandidateSource.forwardFirstNames limits r := by
  have checked : firstPorts.all (fun p => decide (former p = sourceBounds CandidateSource.forwardFirstNames limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem first_part1 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardFirstNames limits) ((source.drop 0).take 40) := by
  prove_bound_transfer first_capacity

private theorem first_part2 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardFirstNames limits) ((source.drop 40).take 35) := by
  prove_bound_transfer first_capacity

private theorem first_part3 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardFirstNames limits) ((source.drop 75).take 39) := by
  prove_bound_transfer first_capacity

private theorem first_part4 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardFirstNames limits) ((source.drop 114).take 41) := by
  prove_bound_transfer first_capacity

private theorem first_part5 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardFirstNames limits) ((source.drop 155).take 36) := by
  prove_bound_transfer first_capacity

private theorem first_part6 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardFirstNames limits) ((source.drop 191).take 35) := by
  prove_bound_transfer first_capacity

private theorem first_part7 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardFirstNames limits) ((source.drop 226).take 35) := by
  prove_bound_transfer first_capacity

private theorem first_part8 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardFirstNames limits) ((source.drop 261).take 33) := by
  prove_bound_transfer first_capacity

private theorem first_part9 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardFirstNames limits) ((source.drop 294).take 35) := by
  prove_bound_transfer first_capacity

private theorem first_slices :
    ((source.drop 0).take 40) ++
    (((source.drop 40).take 35) ++
    (((source.drop 75).take 39) ++
    (((source.drop 114).take 41) ++
    (((source.drop 155).take 36) ++
    (((source.drop 191).take 35) ++
    (((source.drop 226).take 35) ++
    (((source.drop 261).take 33) ++
    (((source.drop 294).take 35))))))))) = (source.take 329) := rfl

private theorem first_bounds (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardFirstNames limits) (source.take 329) := by
  rw [← first_slices]
  exact append (first_part1 M)
    (append (first_part2 M)
    (append (first_part3 M)
    (append (first_part4 M)
    (append (first_part5 M)
    (append (first_part6 M)
    (append (first_part7 M)
    (append (first_part8 M)
    ((first_part9 M)))))))))

theorem first (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (source.take 329) (relabel CandidateSource.forwardFirstNames.symm s) t) :
    Trace M limits (target.take 329) s (relabel CandidateSource.forwardFirstNames t) :=
  CandidateSource.firstScore.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds CandidateSource.forwardFirstNames limits) _ (first_bounds M) _ ran.safe)

#axiomsClean first

private def secondPorts : List RegionName :=
  ["candidate_vadd_8",
   "candidate_vadd_9",
   "candidate_vbmm",
   "candidate_vbmm_2",
   "candidate_vcat",
   "candidate_vcat_1",
   "candidate_vgt_1",
   "candidate_vmasked_fill_3",
   "candidate_vmm_5",
   "candidate_vmul_21",
   "candidate_vsub_3",
   "candidate_vto_copy_21",
   "candidate_vto_copy_28",
   "candidate_vto_copy_29",
   "candidate_vto_copy_30",
   "candidate_vto_copy_31"]

private theorem second_capacity (r : RegionName) (used : r ∈ secondPorts) :
    former r = sourceBounds CandidateSource.forwardSecondNames limits r := by
  have checked : secondPorts.all (fun p => decide (former p = sourceBounds CandidateSource.forwardSecondNames limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem second_part1 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardSecondNames limits) ((source.drop 363).take 32) := by
  prove_bound_transfer second_capacity

private theorem second_part2 (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardSecondNames limits) ((source.drop 395).take 27) := by
  prove_bound_transfer second_capacity

private theorem second_slices :
    ((source.drop 363).take 32) ++
    (((source.drop 395).take 27)) = ((source.drop 363).take 59) := rfl

private theorem second_bounds (M : Algebra Word) :
    Transfers M former (sourceBounds CandidateSource.forwardSecondNames limits) ((source.drop 363).take 59) := by
  rw [← second_slices]
  exact append (second_part1 M)
    ((second_part2 M))

theorem second (M : Algebra Word) (s t : State Word)
    (ran : Trace M former ((source.drop 363).take 59) (relabel CandidateSource.forwardSecondNames.symm s) t) :
    Trace M limits ((target.drop 374).take 59) s (relabel CandidateSource.forwardSecondNames t) :=
  CandidateSource.secondScore.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds CandidateSource.forwardSecondNames limits) _ (second_bounds M) _ ran.safe)

#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateScoreBounds
