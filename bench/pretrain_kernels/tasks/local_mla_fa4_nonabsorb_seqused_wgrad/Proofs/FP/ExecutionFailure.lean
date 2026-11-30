import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_dx.Proofs.FP.ScatterOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_dx.Proofs.FP.ScatterNonabsorb
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_wgrad.SequsedFailure
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000

private def originalPrefix := Kernels.original.surfaceBody.take 415
private def originalSuffix := Kernels.original.surfaceBody.drop 421

theorem original_parts : Kernels.original.surfaceBody =
    originalPrefix ++ (VeriTile.Triton.FP.FA4Seqused.Original.scatterWidth 147456).surfaceBody ++ originalSuffix := rfl

theorem original_fails {α : Type} [Inhabited α] (M : Algebra α) (s : State α) :
    run M Kernels.original.surfaceBody s=none := by
  rw [original_parts,List.append_assoc]
  have failed (t : State α) : run M (VeriTile.Triton.FP.FA4Seqused.Original.scatterWidth 147456).surfaceBody t=none :=
    VeriTile.Triton.FP.FA4Seqused.Original.scatter_fails 147456 M t
  simp only [run_append,failed,Option.bind_none]
  cases run M originalPrefix s <;> rfl

#axiomsClean original_fails

private def candidatePrefix := Kernels.candidate.surfaceBody.take 959
private def candidateSuffix := Kernels.candidate.surfaceBody.drop 965

theorem candidate_parts : Kernels.candidate.surfaceBody =
    candidatePrefix ++ (VeriTile.Triton.FP.FA4Seqused.Nonabsorb.scatterWidth 147456).surfaceBody ++ candidateSuffix := rfl

theorem candidate_fails {α : Type} [Inhabited α] (M : Algebra α) (s : State α) :
    run M Kernels.candidate.surfaceBody s=none := by
  rw [candidate_parts,List.append_assoc]
  have failed (t : State α) : run M (VeriTile.Triton.FP.FA4Seqused.Nonabsorb.scatterWidth 147456).surfaceBody t=none :=
    VeriTile.Triton.FP.FA4Seqused.Nonabsorb.scatter_fails 147456 M t
  simp only [run_append,failed,Option.bind_none]
  cases run M candidatePrefix s <;> rfl

#axiomsClean candidate_fails

theorem code_lengths_distinct : Kernels.original.surfaceBody.length ≠ Kernels.candidate.surfaceBody.length := by
  decide +kernel

#axiomsClean code_lengths_distinct
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_wgrad.SequsedFailure
