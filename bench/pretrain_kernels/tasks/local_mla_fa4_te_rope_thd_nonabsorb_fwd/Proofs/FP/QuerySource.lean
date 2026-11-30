import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.QuerySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 11000000
attribute [local irreducible] Transfers

private abbrev bounds := BufferBounds.bounds
abbrev templateBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
abbrev template := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.candidateBody
abbrev names := ProjectionCorrespondence.names

private def ports : List RegionName :=
  ["input0", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2",
   "candidate_vmm", "candidate_vto_copy_20", "candidate_vpow_3", "candidate_vmean",
   "candidate_vadd_3", "candidate_vrsqrt", "candidate_vmul_13", "candidate_vmul_14",
   "candidate_vto_copy_21", "candidate_vmm_1"]

private theorem capacity (target : Bool) (r : RegionName) (accessed : r ∈ ports) :
    templateBounds r = (if target then sourceBounds names bounds else bounds) r := by
  have checked : ports.all (fun p => decide
      (templateBounds p = (if target then sourceBounds names bounds else bounds) p)) = Bool.true := by
    cases target <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r accessed)

#axiomsClean capacity

private theorem bounds0 {M : Algebra Word} (target : Bool) :
    Transfers M templateBounds (if target then sourceBounds names bounds else bounds)
      (((template Bool.false).drop 80).take 8) := by
  have same := capacity target
  prove_bound_transfer same

#axiomsClean bounds0

private theorem bounds1 {M : Algebra Word} (target : Bool) :
    Transfers M templateBounds (if target then sourceBounds names bounds else bounds)
      (((template Bool.false).drop 88).take 10) := by
  have same := capacity target
  prove_bound_transfer same

#axiomsClean bounds1

private theorem bounds2 {M : Algebra Word} (target : Bool) :
    Transfers M templateBounds (if target then sourceBounds names bounds else bounds)
      (((template Bool.false).drop 98).take 16) := by
  have same := capacity target
  prove_bound_transfer same

#axiomsClean bounds2

private theorem bounds3 {M : Algebra Word} (target : Bool) :
    Transfers M templateBounds (if target then sourceBounds names bounds else bounds)
      (((template Bool.false).drop 114).take 15) := by
  have same := capacity target
  prove_bound_transfer same

#axiomsClean bounds3

private theorem bounds4 {M : Algebra Word} (target : Bool) :
    Transfers M templateBounds (if target then sourceBounds names bounds else bounds)
      (((template Bool.false).drop 129).take 8) := by
  have same := capacity target
  prove_bound_transfer same

#axiomsClean bounds4

private theorem template_parts (shifted : Bool) :
    ((template Bool.false).drop 80).take 8 ++
      (((template Bool.false).drop 88).take 10 ++
      (((template Bool.false).drop 98).take 16 ++
      (((template Bool.false).drop 114).take 15 ++
      (((template Bool.false).drop 129).take 8)))) =
      ((template shifted).drop 80).take 57 := by
  cases shifted <;> rfl

#axiomsClean template_parts

theorem transfer {M : Algebra Word} (target shifted : Bool) :
    Transfers M templateBounds (if target then sourceBounds names bounds else bounds)
      ((template shifted).drop 80 |>.take 57) := by
  rw [← template_parts shifted]
  exact append (bounds0 target)
    (append (bounds1 target)
    (append (bounds2 target)
    (append (bounds3 target) (bounds4 target))))

#axiomsClean transfer

private theorem take_correspondence {left right : List ComputeStmt}
    (same : ProgramCorrespondence names left right) (count : Nat) :
    ProgramCorrespondence names (left.take count) (right.take count) := by
  induction same generalizing count with
  | empty => cases count <;> exact .empty
  | cons statement _ ih =>
    cases count with
    | zero => exact .empty
    | succ remaining => exact .cons statement (ih remaining)

#axiomsClean take_correspondence

theorem rename_source (shifted : Bool) :
    ProgramCorrespondence names ((template shifted).drop 80 |>.take 57)
      ((SourceLayout.referenceBody shifted).drop 195 |>.take 57) := by
  have source : (ProjectionCorrespondence.candidate shifted).take 57 =
      ((template shifted).drop 80).take 57 := by
    cases shifted <;> rfl
  have target : (ProjectionCorrespondence.reference shifted).take 57 =
      ((SourceLayout.referenceBody shifted).drop 195).take 57 := by
    cases shifted <;> rfl
  have prefixProof := take_correspondence (ProjectionCorrespondence.bind shifted) 57
  exact source ▸ target ▸ prefixProof

#axiomsClean rename_source

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.QuerySource
