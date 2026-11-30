import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
attribute [local irreducible] Transfers

private abbrev oldBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev newBody := SourceLayout.candidate
private abbrev oldBounds := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
private abbrev newBounds := BufferBounds.bounds

private def registerSwaps : List (RegName × RegName) :=
  []

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vto_copy_16", "candidate_vto_copy_20"),
   ("candidate_vpow_1", "candidate_vpow_3"),
   ("candidate_vmul_7", "candidate_vmul_13"),
   ("candidate_vmul_8", "candidate_vmul_14"),
   ("candidate_vto_copy_17", "candidate_vto_copy_21"),
   ("candidate_vto_copy_18", "candidate_vto_copy_22"),
   ("candidate_vpow_2", "candidate_vpow_4"),
   ("candidate_vmul_9", "candidate_vmul_15"),
   ("candidate_vmul_10", "candidate_vmul_16"),
   ("candidate_vto_copy_19", "candidate_vto_copy_23")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd",
   "candidate_vadd_1",
   "candidate_vadd_2",
   "candidate_vadd_3",
   "candidate_vmean",
   "candidate_vmean_1",
   "candidate_vmm",
   "candidate_vmm_1",
   "candidate_vmm_2",
   "candidate_vmul",
   "candidate_vmul_1",
   "candidate_vmul_10",
   "candidate_vmul_2",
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
   "candidate_vto_copy",
   "candidate_vto_copy_1",
   "candidate_vto_copy_16",
   "candidate_vto_copy_17",
   "candidate_vto_copy_18",
   "candidate_vto_copy_19",
   "candidate_vto_copy_2",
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
   "parameter6"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    oldBounds r = sourceBounds names newBounds r := by
  have checked : ports.all (fun p => decide (oldBounds p = sourceBounds names newBounds p)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem source0 : ProgramCorrespondence names ((oldBody.drop 0).take 20) ((newBody.drop 0).take 20) := by
  prove_reduction_correspondence

private theorem capacity0 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 0).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source0
#axiomsClean capacity0

private theorem source1 : ProgramCorrespondence names ((oldBody.drop 20).take 20) ((newBody.drop 20).take 20) := by
  prove_reduction_correspondence

private theorem capacity1 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 20).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source1
#axiomsClean capacity1

private theorem source2 : ProgramCorrespondence names ((oldBody.drop 40).take 20) ((newBody.drop 40).take 20) := by
  prove_reduction_correspondence

private theorem capacity2 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 40).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source2
#axiomsClean capacity2

private theorem source3 : ProgramCorrespondence names ((oldBody.drop 60).take 20) ((newBody.drop 60).take 20) := by
  prove_reduction_correspondence

private theorem capacity3 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 60).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source3
#axiomsClean capacity3

private theorem source4 : ProgramCorrespondence names ((oldBody.drop 80).take 24) ((newBody.drop 80).take 24) := by
  prove_reduction_correspondence

private theorem capacity4 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 80).take 24) := by
  prove_bound_transfer capacity

#axiomsClean source4
#axiomsClean capacity4

private theorem source5 : ProgramCorrespondence names ((oldBody.drop 104).take 20) ((newBody.drop 104).take 20) := by
  prove_reduction_correspondence

private theorem capacity5 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 104).take 20) := by
  prove_bound_transfer capacity

#axiomsClean source5
#axiomsClean capacity5

private theorem source6 : ProgramCorrespondence names ((oldBody.drop 124).take 26) ((newBody.drop 124).take 26) := by
  prove_reduction_correspondence

private theorem capacity6 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 124).take 26) := by
  prove_bound_transfer capacity

#axiomsClean source6
#axiomsClean capacity6

private theorem source7 : ProgramCorrespondence names ((oldBody.drop 150).take 21) ((newBody.drop 150).take 21) := by
  prove_reduction_correspondence

private theorem capacity7 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 150).take 21) := by
  prove_bound_transfer capacity

#axiomsClean source7
#axiomsClean capacity7

private theorem source8 : ProgramCorrespondence names ((oldBody.drop 171).take 15) ((newBody.drop 171).take 15) := by
  prove_reduction_correspondence

private theorem capacity8 (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 171).take 15) := by
  prove_bound_transfer capacity

#axiomsClean source8
#axiomsClean capacity8

private theorem old_partition : ((oldBody.drop 0).take 20) ++
      (((oldBody.drop 20).take 20) ++
      (((oldBody.drop 40).take 20) ++
      (((oldBody.drop 60).take 20) ++
      (((oldBody.drop 80).take 24) ++
      (((oldBody.drop 104).take 20) ++
      (((oldBody.drop 124).take 26) ++
      (((oldBody.drop 150).take 21) ++
      (((oldBody.drop 171).take 15))))))))) = ((oldBody.drop 0).take 186) := rfl

private theorem new_partition : ((newBody.drop 0).take 20) ++
      (((newBody.drop 20).take 20) ++
      (((newBody.drop 40).take 20) ++
      (((newBody.drop 60).take 20) ++
      (((newBody.drop 80).take 24) ++
      (((newBody.drop 104).take 20) ++
      (((newBody.drop 124).take 26) ++
      (((newBody.drop 150).take 21) ++
      (((newBody.drop 171).take 15))))))))) = ((newBody.drop 0).take 186) := rfl

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (next : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact next
  | cons step _ ih => exact .cons step ih

private theorem correspondence : ProgramCorrespondence names ((oldBody.drop 0).take 186) ((newBody.drop 0).take 186) := by
  rw [← old_partition, ← new_partition]
  exact join (source0)
    (join (source1)
    (join (source2)
    (join (source3)
    (join (source4)
    (join (source5)
    (join (source6)
    (join (source7)
    (source8))))))))

private theorem transfer_bounds (M : Algebra Word) :
    Transfers M oldBounds (sourceBounds names newBounds) ((oldBody.drop 0).take 186) := by
  rw [← old_partition]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity0 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity1 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity2 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity3 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity4 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity5 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity6 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity7 M)
    (capacity8 M))))))))

#axiomsClean old_partition
#axiomsClean new_partition
#axiomsClean join
#axiomsClean correspondence
#axiomsClean transfer_bounds

theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M oldBounds ((oldBody.drop 0).take 186) (relabel names.symm s) t) :
    Trace M newBounds ((newBody.drop 0).take 186) s (relabel names t) := by
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldBounds
    (sourceBounds names newBounds) _ (transfer_bounds M) _ ran.safe
  obtain ⟨actual, safe⟩ := correspondence.transfer M newBounds s t ran.ran safety
  exact ⟨actual, safe⟩

#axiomsClean capacity
#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateProjectionSource
