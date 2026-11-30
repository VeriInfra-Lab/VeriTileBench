import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.ProjectionSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)


noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 17000000
attribute [local irreducible] Transfers

private abbrev old := local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout.candidateBody Bool.true
private abbrev former := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
abbrev caps := BufferBounds.bounds

abbrev body := Kernels.candidate.surfaceBody

private def ports : List RegionName :=
  ["candidate_vadd",
   "candidate_vadd_1",
   "candidate_vmul",
   "candidate_vmul_1",
   "candidate_vmul_2",
   "candidate_vmul_3",
   "candidate_vmul_4",
   "candidate_vmul_5",
   "candidate_vmul_6",
   "candidate_vto_copy",
   "candidate_vto_copy_1",
   "candidate_vto_copy_2",
   "candidate_vto_copy_3",
   "candidate_vto_copy_4",
   "candidate_vto_copy_5",
   "candidate_vto_copy_6",
   "parameter0",
   "parameter1",
   "parameter2",
   "parameter3",
   "parameter4",
   "parameter5",
   "parameter6"]

private theorem capacity (r : RegionName) (member : r ∈ ports) : former r = caps r := by
  have all : ports.all (fun p => decide (former p = caps p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r member)

private theorem first (M : Algebra Word) : Transfers M former (caps) (old.take 32) := by
  have capacityAt := capacity
  prove_bound_transfer capacityAt

private theorem middle (M : Algebra Word) :
    Transfers M former (caps) ((old.drop 32).take 32) := by
  have capacityAt := capacity
  prove_bound_transfer capacityAt

private theorem last (M : Algebra Word) :
    Transfers M former (caps) ((old.drop 64).take 16) := by
  have capacityAt := capacity
  prove_bound_transfer capacityAt

private theorem layout :
    (old.take 32) ++ ((old.drop 32).take 32 ++ (old.drop 64).take 16) = old.take 80 := rfl

private theorem source : old.take 80 = body.take 80 := rfl

abbrev machine (rest : Algebra Word) :=
  local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend (withKeyWidth rest)

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (machine rest) (caps) (body.take 80) s t ∧ Prepared "candidate_" t := by
  let m := local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile
    (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.withSincos (withKeyWidth rest))
  obtain ⟨t, ran, data⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun.candidate m Bool.true s input
  have capacityAt : Transfers (machine rest) former (caps) (old.take 80) :=
    layout ▸ append (first _) (append (middle _) (last _))
  exact ⟨t, pin ⟨ran.ran, trace _ _ _ _ capacityAt _ ran.safe⟩ source, data⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.ProjectionSource
