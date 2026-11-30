import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At329
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At333
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At337
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At342
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of821
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of826
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of831
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of835
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From329
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s329 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 329 37) s329 t := by
  obtain ⟨s333,t329⟩ := PanelSafety.Matrix.At329.At329.execute M s329
  obtain ⟨s337,t333⟩ := PanelSafety.Matrix.At333.At333.execute M s333
  obtain ⟨s342,t337⟩ := PanelSafety.Pointwise.At337.At337.execute M s337
  obtain ⟨s347,t342⟩ := PanelSafety.Pointwise.At342.At342.execute M s342
  obtain ⟨s352,t347⟩ := PanelSafety.Repeats.Of821.At347.execute M s347
  obtain ⟨s357,t352⟩ := PanelSafety.Repeats.Of826.At352.execute M s352
  obtain ⟨s361,t357⟩ := PanelSafety.Repeats.Of831.At357.execute M s357
  obtain ⟨s366,t361⟩ := PanelSafety.Repeats.Of835.At361.execute M s361
  exact ⟨s366, pin (t329.concat (t333.concat (t337.concat (t342.concat (t347.concat (t352.concat (t357.concat (t361)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From329
