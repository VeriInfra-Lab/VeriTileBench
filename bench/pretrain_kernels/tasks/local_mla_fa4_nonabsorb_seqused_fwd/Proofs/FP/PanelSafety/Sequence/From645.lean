import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of566
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of570
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At653
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of579
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of821
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of431
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of436
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of440
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From645
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s645 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 645 37) s645 t := by
  obtain ⟨s649,t645⟩ := PanelSafety.Repeats.Of566.At645.execute M s645
  obtain ⟨s653,t649⟩ := PanelSafety.Repeats.Of570.At649.execute M s649
  obtain ⟨s658,t653⟩ := PanelSafety.Pointwise.At653.At653.execute M s653
  obtain ⟨s663,t658⟩ := PanelSafety.Repeats.Of579.At658.execute M s658
  obtain ⟨s668,t663⟩ := PanelSafety.Repeats.Of821.At663.execute M s663
  obtain ⟨s673,t668⟩ := PanelSafety.Repeats.Of431.At668.execute M s668
  obtain ⟨s677,t673⟩ := PanelSafety.Repeats.Of436.At673.execute M s673
  obtain ⟨s682,t677⟩ := PanelSafety.Repeats.Of440.At677.execute M s677
  exact ⟨s682, pin (t645.concat (t649.concat (t653.concat (t658.concat (t663.concat (t668.concat (t673.concat (t677)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From645
