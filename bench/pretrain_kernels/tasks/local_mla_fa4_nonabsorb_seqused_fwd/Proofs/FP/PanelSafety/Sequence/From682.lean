import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of445
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of844
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of453
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of457
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of462
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of473
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of478
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of877
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From682
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s682 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 682 42) s682 t := by
  obtain ⟨s686,t682⟩ := PanelSafety.Repeats.Of445.At682.execute M s682
  obtain ⟨s690,t686⟩ := PanelSafety.Repeats.Of844.At686.execute M s686
  obtain ⟨s694,t690⟩ := PanelSafety.Repeats.Of453.At690.execute M s690
  obtain ⟨s699,t694⟩ := PanelSafety.Repeats.Of457.At694.execute M s694
  obtain ⟨s710,t699⟩ := PanelSafety.Repeats.Of462.At699.execute M s699
  obtain ⟨s715,t710⟩ := PanelSafety.Repeats.Of473.At710.execute M s710
  obtain ⟨s719,t715⟩ := PanelSafety.Repeats.Of478.At715.execute M s715
  obtain ⟨s724,t719⟩ := PanelSafety.Repeats.Of877.At719.execute M s719
  exact ⟨s724, pin (t682.concat (t686.concat (t690.concat (t694.concat (t699.concat (t710.concat (t715.concat (t719)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From682
