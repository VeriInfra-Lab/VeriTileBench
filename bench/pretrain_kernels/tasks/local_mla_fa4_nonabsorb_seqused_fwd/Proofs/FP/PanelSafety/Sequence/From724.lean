import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of566
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of570
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At732
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of579
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of821
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of510
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of515
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of519
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From724
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s724 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 724 37) s724 t := by
  obtain ⟨s728,t724⟩ := PanelSafety.Repeats.Of566.At724.execute M s724
  obtain ⟨s732,t728⟩ := PanelSafety.Repeats.Of570.At728.execute M s728
  obtain ⟨s737,t732⟩ := PanelSafety.Pointwise.At732.At732.execute M s732
  obtain ⟨s742,t737⟩ := PanelSafety.Repeats.Of579.At737.execute M s737
  obtain ⟨s747,t742⟩ := PanelSafety.Repeats.Of821.At742.execute M s742
  obtain ⟨s752,t747⟩ := PanelSafety.Repeats.Of510.At747.execute M s747
  obtain ⟨s756,t752⟩ := PanelSafety.Repeats.Of515.At752.execute M s752
  obtain ⟨s761,t756⟩ := PanelSafety.Repeats.Of519.At756.execute M s756
  exact ⟨s761, pin (t724.concat (t728.concat (t732.concat (t737.concat (t742.concat (t747.concat (t752.concat (t756)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From724
