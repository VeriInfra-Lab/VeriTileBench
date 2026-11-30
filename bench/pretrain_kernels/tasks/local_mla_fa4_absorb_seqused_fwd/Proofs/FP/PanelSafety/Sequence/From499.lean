import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At499
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At504
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of992
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of997
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At521
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At525
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At530
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At535
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From499
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s499 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 499 40) s499 t := by
  obtain ⟨s504,t499⟩ := PanelSafety.Pointwise.At499.At499.execute M s499
  obtain ⟨s512,t504⟩ := PanelSafety.Matrix.At504.At504.execute M s504
  obtain ⟨s517,t512⟩ := PanelSafety.Repeats.Of992.At512.execute M s512
  obtain ⟨s521,t517⟩ := PanelSafety.Repeats.Of997.At517.execute M s517
  obtain ⟨s525,t521⟩ := PanelSafety.Matrix.At521.At521.execute M s521
  obtain ⟨s530,t525⟩ := PanelSafety.Pointwise.At525.At525.execute M s525
  obtain ⟨s535,t530⟩ := PanelSafety.Pointwise.At530.At530.execute M s530
  obtain ⟨s539,t535⟩ := PanelSafety.Matrix.At535.At535.execute M s535
  exact ⟨s539, pin (t499.concat (t504.concat (t512.concat (t517.concat (t521.concat (t525.concat (t530.concat (t535)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From499
