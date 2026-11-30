import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of445
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of844
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of453
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of457
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of462
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of473
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of478
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of877
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From919
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s919 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 919 42) s919 t := by
  obtain ⟨s923,t919⟩ := PanelSafety.Repeats.Of445.At919.execute M s919
  obtain ⟨s927,t923⟩ := PanelSafety.Repeats.Of844.At923.execute M s923
  obtain ⟨s931,t927⟩ := PanelSafety.Repeats.Of453.At927.execute M s927
  obtain ⟨s936,t931⟩ := PanelSafety.Repeats.Of457.At931.execute M s931
  obtain ⟨s947,t936⟩ := PanelSafety.Repeats.Of462.At936.execute M s936
  obtain ⟨s952,t947⟩ := PanelSafety.Repeats.Of473.At947.execute M s947
  obtain ⟨s956,t952⟩ := PanelSafety.Repeats.Of478.At952.execute M s952
  obtain ⟨s961,t956⟩ := PanelSafety.Repeats.Of877.At956.execute M s956
  exact ⟨s961, pin (t919.concat (t923.concat (t927.concat (t931.concat (t936.concat (t947.concat (t952.concat (t956)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From919
