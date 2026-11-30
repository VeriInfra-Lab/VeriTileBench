import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At453
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At461
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At466
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At471
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of955
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At479
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At483
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At488
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From453
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s453 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 453 46) s453 t := by
  obtain ⟨s461,t453⟩ := PanelSafety.Matrix.At453.At453.execute M s453
  obtain ⟨s466,t461⟩ := PanelSafety.Pointwise.At461.At461.execute M s461
  obtain ⟨s471,t466⟩ := PanelSafety.Pointwise.At466.At466.execute M s466
  obtain ⟨s475,t471⟩ := PanelSafety.Pointwise.At471.At471.execute M s471
  obtain ⟨s479,t475⟩ := PanelSafety.Repeats.Of955.At475.execute M s475
  obtain ⟨s483,t479⟩ := PanelSafety.Pointwise.At479.At479.execute M s479
  obtain ⟨s488,t483⟩ := PanelSafety.Pointwise.At483.At483.execute M s483
  obtain ⟨s499,t488⟩ := PanelSafety.Pointwise.At488.At488.execute M s488
  exact ⟨s499, pin (t453.concat (t461.concat (t466.concat (t471.concat (t475.concat (t479.concat (t483.concat (t488)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From453
