import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At713
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At717
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At722
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of439
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of923
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At736
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of453
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of461
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From713
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s713 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 713 41) s713 t := by
  obtain ⟨s717,t713⟩ := PanelSafety.Matrix.At713.At713.execute M s713
  obtain ⟨s722,t717⟩ := PanelSafety.Pointwise.At717.At717.execute M s717
  obtain ⟨s727,t722⟩ := PanelSafety.Pointwise.At722.At722.execute M s722
  obtain ⟨s731,t727⟩ := PanelSafety.Repeats.Of439.At727.execute M s727
  obtain ⟨s736,t731⟩ := PanelSafety.Repeats.Of923.At731.execute M s731
  obtain ⟨s741,t736⟩ := PanelSafety.Pointwise.At736.At736.execute M s736
  obtain ⟨s749,t741⟩ := PanelSafety.Repeats.Of453.At741.execute M s741
  obtain ⟨s754,t749⟩ := PanelSafety.Repeats.Of461.At749.execute M s749
  exact ⟨s754, pin (t713.concat (t717.concat (t722.concat (t727.concat (t731.concat (t736.concat (t741.concat (t749)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From713
