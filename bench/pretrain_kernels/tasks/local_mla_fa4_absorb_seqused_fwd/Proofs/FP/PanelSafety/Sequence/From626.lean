import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At626
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of919
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of923
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At640
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of933
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of941
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of946
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of951
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From626
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s626 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 626 41) s626 t := by
  obtain ⟨s631,t626⟩ := PanelSafety.Pointwise.At626.At626.execute M s626
  obtain ⟨s635,t631⟩ := PanelSafety.Repeats.Of919.At631.execute M s631
  obtain ⟨s640,t635⟩ := PanelSafety.Repeats.Of923.At635.execute M s635
  obtain ⟨s645,t640⟩ := PanelSafety.Pointwise.At640.At640.execute M s640
  obtain ⟨s653,t645⟩ := PanelSafety.Repeats.Of933.At645.execute M s645
  obtain ⟨s658,t653⟩ := PanelSafety.Repeats.Of941.At653.execute M s653
  obtain ⟨s663,t658⟩ := PanelSafety.Repeats.Of946.At658.execute M s658
  obtain ⟨s667,t663⟩ := PanelSafety.Repeats.Of951.At663.execute M s663
  exact ⟨s667, pin (t626.concat (t631.concat (t635.concat (t640.concat (t645.concat (t653.concat (t658.concat (t663)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From626
