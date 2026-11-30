import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of955
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of959
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of963
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of968
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of979
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At696
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of992
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of997
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From667
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s667 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 667 46) s667 t := by
  obtain ⟨s671,t667⟩ := PanelSafety.Repeats.Of955.At667.execute M s667
  obtain ⟨s675,t671⟩ := PanelSafety.Repeats.Of959.At671.execute M s671
  obtain ⟨s680,t675⟩ := PanelSafety.Repeats.Of963.At675.execute M s675
  obtain ⟨s691,t680⟩ := PanelSafety.Repeats.Of968.At680.execute M s680
  obtain ⟨s696,t691⟩ := PanelSafety.Repeats.Of979.At691.execute M s691
  obtain ⟨s704,t696⟩ := PanelSafety.Matrix.At696.At696.execute M s696
  obtain ⟨s709,t704⟩ := PanelSafety.Repeats.Of992.At704.execute M s704
  obtain ⟨s713,t709⟩ := PanelSafety.Repeats.Of997.At709.execute M s709
  exact ⟨s713, pin (t667.concat (t671.concat (t675.concat (t680.concat (t691.concat (t696.concat (t704.concat (t709)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From667
