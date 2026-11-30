import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.ReferenceSource.Part3

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice names)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private theorem integer_to_real (names : Renaming) {shape : TileShape} {x y : Op .int shape}
    (inside : OpCorrespondence names x y) : OpCorrespondence names (.intToReal x) (.intToReal y) := by
  constructor
  · intro α _ M precision s
    simp only [FP.Structural.evalOp, inside.evaluation]
  · intro α _ M precision bounds s
    simp only [Safety.safeOp, inside.safety]

private theorem first_cast : ProgramCorrespondence names (slice donor 89 1) (slice target 89 1) := by
  refine .cons (assignment_between _ _ _ _ _ rfl (integer_to_real _ ?_)) .empty
  prove_position_correspondence

private theorem second_cast : ProgramCorrespondence names (slice donor 114 1) (slice target 114 1) := by
  refine .cons (assignment_between _ _ _ _ _ rfl (integer_to_real _ ?_)) .empty
  prove_position_correspondence

private theorem before_first : ProgramCorrespondence names (slice donor 80 9) (slice target 80 9) := by
  prove_position_correspondence

private theorem between_casts : ProgramCorrespondence names (slice donor 90 24) (slice target 90 24) := by
  prove_position_correspondence

private theorem after_second : ProgramCorrespondence names (slice donor 115 5) (slice target 115 5) := by
  prove_position_correspondence

theorem corresponds : ProgramCorrespondence names (slice donor 80 40) (slice target 80 40) :=
  join before_first (join first_cast (join between_casts (join second_cast after_second)))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 80 40) := by
  have capacityAt := capacity
  prove_bound_transfer capacityAt

#axiomsClean corresponds
#axiomsClean bounded

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.ReferenceSource.Part3
