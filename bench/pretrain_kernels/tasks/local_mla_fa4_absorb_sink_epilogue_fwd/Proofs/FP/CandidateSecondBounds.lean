import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.CandidateBindings
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateSecondBounds
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open CandidateBindings (secondScoresNames)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers

private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev renamed := sourceBounds secondScoresNames WitnessInput.bounds
private abbrev candidateDonor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private def ports : List RegionName :=
  ["candidate_vadd_8", "candidate_vadd_9", "candidate_vbmm", "candidate_vbmm_2", "candidate_vcat",
   "candidate_vcat_1", "candidate_vgt_1", "candidate_vmasked_fill_3", "candidate_vmm_5",
   "candidate_vmul_20", "candidate_vsub_3", "candidate_vto_copy_19", "candidate_vto_copy_25",
   "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28"]

private theorem same_capacity (r : RegionName) (listed : r ∈ ports) : limits r = renamed r := by
  have checked : ports.all (fun p => decide (limits p = renamed p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r listed)


private theorem front (M : Algebra Word) :
    Transfers M limits renamed ((candidateDonor.drop 343).take 32) := by
  prove_bound_transfer same_capacity

private theorem back (M : Algebra Word) :
    Transfers M limits renamed ((candidateDonor.drop 375).take 27) := by
  prove_bound_transfer same_capacity

private theorem pieces :
    ((candidateDonor.drop 343).take 32) ++ ((candidateDonor.drop 375).take 27) =
      ((candidateDonor.drop 343).take 59) := rfl

theorem safe (M : Algebra Word) (s : State Word)
    (known : Safety.traceSafeList M limits ((candidateDonor.drop 343).take 59) s) :
    Safety.traceSafeList M renamed ((candidateDonor.drop 343).take 59) s := by
  apply trace M limits renamed _ ?_ s known
  rw [← pieces]
  exact append (front M) (back M)

#axiomsClean safe
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateSecondBounds
