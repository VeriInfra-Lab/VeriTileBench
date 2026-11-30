import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At445
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of844
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At453
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At457
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At462
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At473
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At478
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of877
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From445
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s445 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 445 42) s445 t := by
  obtain ⟨s449,t445⟩ := PanelSafety.Pointwise.At445.At445.execute M s445
  obtain ⟨s453,t449⟩ := PanelSafety.Repeats.Of844.At449.execute M s449
  obtain ⟨s457,t453⟩ := PanelSafety.Pointwise.At453.At453.execute M s453
  obtain ⟨s462,t457⟩ := PanelSafety.Pointwise.At457.At457.execute M s457
  obtain ⟨s473,t462⟩ := PanelSafety.Pointwise.At462.At462.execute M s462
  obtain ⟨s478,t473⟩ := PanelSafety.Pointwise.At473.At473.execute M s473
  obtain ⟨s482,t478⟩ := PanelSafety.Matrix.At478.At478.execute M s478
  obtain ⟨s487,t482⟩ := PanelSafety.Repeats.Of877.At482.execute M s482
  exact ⟨s487, pin (t445.concat (t449.concat (t453.concat (t457.concat (t462.concat (t473.concat (t478.concat (t482)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From445
