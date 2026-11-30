import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of840
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of844
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of848
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of852
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of857
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of868
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of873
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of877
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From603
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s603 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 603 42) s603 t := by
  obtain ⟨s607,t603⟩ := PanelSafety.Repeats.Of840.At603.execute M s603
  obtain ⟨s611,t607⟩ := PanelSafety.Repeats.Of844.At607.execute M s607
  obtain ⟨s615,t611⟩ := PanelSafety.Repeats.Of848.At611.execute M s611
  obtain ⟨s620,t615⟩ := PanelSafety.Repeats.Of852.At615.execute M s615
  obtain ⟨s631,t620⟩ := PanelSafety.Repeats.Of857.At620.execute M s620
  obtain ⟨s636,t631⟩ := PanelSafety.Repeats.Of868.At631.execute M s631
  obtain ⟨s640,t636⟩ := PanelSafety.Repeats.Of873.At636.execute M s636
  obtain ⟨s645,t640⟩ := PanelSafety.Repeats.Of877.At640.execute M s640
  exact ⟨s645, pin (t603.concat (t607.concat (t611.concat (t615.concat (t620.concat (t631.concat (t636.concat (t640)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From603
