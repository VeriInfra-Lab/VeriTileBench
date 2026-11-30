import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAngleRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateQueryRotation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile
  (backend withSincos)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 17000000
attribute [local irreducible] Transfers

private abbrev rotaryBody :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev rotaryBounds :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.BufferBounds.bounds

private def ports : List RegionName :=
  ["candidate_vdiv_2", "candidate_vpow_5", "candidate_vreciprocal_2", "candidate_vmul_17",
    "candidate_vmul_18", "candidate_vcos_2", "candidate_vto_copy_24", "candidate_vsin_2",
    "candidate_vto_copy_25", "candidate_vneg", "candidate_vmm_1", "candidate_vstack",
    "candidate_vmul_19", "candidate_vmul_20", "candidate_vadd_4"]

private theorem capacity (r : RegionName) (found : r ∈ ports) :
    rotaryBounds r = BufferBounds.bounds r := by
  have checked : ports.all (fun p => decide (rotaryBounds p = BufferBounds.bounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r found)

private theorem angle_capacity (M : Algebra Word) :
    Transfers M rotaryBounds BufferBounds.bounds ((rotaryBody.drop 186).take 25) := by
  prove_bound_transfer capacity

private theorem rotate_capacity (M : Algebra Word) :
    Transfers M rotaryBounds BufferBounds.bounds ((rotaryBody.drop 211).take 45) := by
  prove_bound_transfer capacity

private theorem keeps_query :
    ((rotaryBody.drop 186).take 25).all (avoids "candidate_vmm_1") = Bool.true := by
  decide +kernel

private theorem keeps_angles :
    ((rotaryBody.drop 211).take 45).all (avoids "candidate_vmul_18") = Bool.true := by
  decide +kernel

private theorem partition :
    (rotaryBody.drop 186).take 25 ++ (rotaryBody.drop 211).take 45 =
      (SourceLayout.candidate.drop 186).take 70 := by
  rw [← SourceLayout.candidate_query_rotation]
  rfl

theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 393216 (fun i =>
      bf (headLane Bool.true (decide (i % 192 = 0))))) :
    ∃ t, Trace (backend (withKeyWidth rest)) BufferBounds.bounds
      ((SourceLayout.candidate.drop 186).take 70) s t ∧
      MemoryAs t "candidate_vadd_4" 1024 (fun _ => bf plus16) ∧
      OriginLanes t "candidate_vmul_18" (fun _ => zero32) := by
  let M := backend (withKeyWidth rest)
  obtain ⟨u, angles, firstRow⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAngleRun.execute
      (withKeyWidth (withSincos rest)) s
  have first : Trace M BufferBounds.bounds ((rotaryBody.drop 186).take 25) s u :=
    ⟨angles.ran, VeriTile.Triton.FP.AbsorbCandidateBounds.trace M rotaryBounds
      BufferBounds.bounds _ (angle_capacity M) s angles.safe⟩
  have keepQuery : MemoryAs u "candidate_vmm_1" 393216 (fun i =>
      bf (headLane Bool.true (decide (i % 192 = 0)))) :=
    fun i h => (preserved M "candidate_vmm_1" i _ keeps_query s u first.ran).trans (query i h)
  obtain ⟨t, rotation, zeros⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotationRun.query
      (withSincos rest) u firstRow keepQuery
  have next : Trace M BufferBounds.bounds ((rotaryBody.drop 211).take 45) u t :=
    ⟨rotation.ran, VeriTile.Triton.FP.AbsorbCandidateBounds.trace M rotaryBounds
      BufferBounds.bounds _ (rotate_capacity M) u rotation.safe⟩
  refine ⟨t, partition ▸ first.concat next, zeros, ?_⟩
  intro i
  exact (preserved M "candidate_vmul_18" i.val _ keeps_angles u t next.ran).trans (firstRow i)

#axiomsClean capacity
#axiomsClean angle_capacity
#axiomsClean rotate_capacity
#axiomsClean keeps_query
#axiomsClean keeps_angles
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateQueryRotation
