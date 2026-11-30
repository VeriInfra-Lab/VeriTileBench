import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of466
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of471
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of955
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of479
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of483
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of488
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of499
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At792
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From754
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s754 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 754 46) s754 t := by
  obtain ⟨s759,t754⟩ := PanelSafety.Repeats.Of466.At754.execute M s754
  obtain ⟨s763,t759⟩ := PanelSafety.Repeats.Of471.At759.execute M s759
  obtain ⟨s767,t763⟩ := PanelSafety.Repeats.Of955.At763.execute M s763
  obtain ⟨s771,t767⟩ := PanelSafety.Repeats.Of479.At767.execute M s767
  obtain ⟨s776,t771⟩ := PanelSafety.Repeats.Of483.At771.execute M s771
  obtain ⟨s787,t776⟩ := PanelSafety.Repeats.Of488.At776.execute M s776
  obtain ⟨s792,t787⟩ := PanelSafety.Repeats.Of499.At787.execute M s787
  obtain ⟨s800,t792⟩ := PanelSafety.Matrix.At792.At792.execute M s792
  exact ⟨s800, pin (t754.concat (t759.concat (t763.concat (t767.concat (t771.concat (t776.concat (t787.concat (t792)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From754
