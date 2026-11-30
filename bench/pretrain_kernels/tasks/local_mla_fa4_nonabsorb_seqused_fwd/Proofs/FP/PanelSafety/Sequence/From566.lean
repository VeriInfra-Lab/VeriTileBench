import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At566
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At570
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At574
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At579
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of821
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of826
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of831
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of835
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From566
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s566 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 566 37) s566 t := by
  obtain ⟨s570,t566⟩ := PanelSafety.Matrix.At566.At566.execute M s566
  obtain ⟨s574,t570⟩ := PanelSafety.Matrix.At570.At570.execute M s570
  obtain ⟨s579,t574⟩ := PanelSafety.Pointwise.At574.At574.execute M s574
  obtain ⟨s584,t579⟩ := PanelSafety.Pointwise.At579.At579.execute M s579
  obtain ⟨s589,t584⟩ := PanelSafety.Repeats.Of821.At584.execute M s584
  obtain ⟨s594,t589⟩ := PanelSafety.Repeats.Of826.At589.execute M s589
  obtain ⟨s598,t594⟩ := PanelSafety.Repeats.Of831.At594.execute M s594
  obtain ⟨s603,t598⟩ := PanelSafety.Repeats.Of835.At598.execute M s598
  exact ⟨s603, pin (t566.concat (t570.concat (t574.concat (t579.concat (t584.concat (t589.concat (t594.concat (t598)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From566
