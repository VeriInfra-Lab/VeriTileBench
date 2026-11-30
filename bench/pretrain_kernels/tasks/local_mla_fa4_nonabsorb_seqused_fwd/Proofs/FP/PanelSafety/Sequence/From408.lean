import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of329
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of333
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At416
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of342
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of821
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At431
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At436
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At440
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From408
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s408 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 408 37) s408 t := by
  obtain ⟨s412,t408⟩ := PanelSafety.Repeats.Of329.At408.execute M s408
  obtain ⟨s416,t412⟩ := PanelSafety.Repeats.Of333.At412.execute M s412
  obtain ⟨s421,t416⟩ := PanelSafety.Pointwise.At416.At416.execute M s416
  obtain ⟨s426,t421⟩ := PanelSafety.Repeats.Of342.At421.execute M s421
  obtain ⟨s431,t426⟩ := PanelSafety.Repeats.Of821.At426.execute M s426
  obtain ⟨s436,t431⟩ := PanelSafety.Pointwise.At431.At431.execute M s431
  obtain ⟨s440,t436⟩ := PanelSafety.Matrix.At436.At436.execute M s436
  obtain ⟨s445,t440⟩ := PanelSafety.Pointwise.At440.At440.execute M s440
  exact ⟨s445, pin (t408.concat (t412.concat (t416.concat (t421.concat (t426.concat (t431.concat (t436.concat (t440)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From408
