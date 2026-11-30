import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of329
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of333
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At495
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of342
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of821
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At510
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At515
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At519
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From487
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s487 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 487 37) s487 t := by
  obtain ⟨s491,t487⟩ := PanelSafety.Repeats.Of329.At487.execute M s487
  obtain ⟨s495,t491⟩ := PanelSafety.Repeats.Of333.At491.execute M s491
  obtain ⟨s500,t495⟩ := PanelSafety.Pointwise.At495.At495.execute M s495
  obtain ⟨s505,t500⟩ := PanelSafety.Repeats.Of342.At500.execute M s500
  obtain ⟨s510,t505⟩ := PanelSafety.Repeats.Of821.At505.execute M s505
  obtain ⟨s515,t510⟩ := PanelSafety.Pointwise.At510.At510.execute M s510
  obtain ⟨s519,t515⟩ := PanelSafety.Matrix.At515.At515.execute M s515
  obtain ⟨s524,t519⟩ := PanelSafety.Pointwise.At519.At519.execute M s519
  exact ⟨s524, pin (t487.concat (t491.concat (t495.concat (t500.concat (t505.concat (t510.concat (t515.concat (t519)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From487
