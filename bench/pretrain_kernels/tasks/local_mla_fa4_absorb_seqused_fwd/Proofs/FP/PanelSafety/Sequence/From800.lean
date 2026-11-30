import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of992
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of997
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At809
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At813
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At818
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of535
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of923
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At832
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From800
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s800 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 800 37) s800 t := by
  obtain ⟨s805,t800⟩ := PanelSafety.Repeats.Of992.At800.execute M s800
  obtain ⟨s809,t805⟩ := PanelSafety.Repeats.Of997.At805.execute M s805
  obtain ⟨s813,t809⟩ := PanelSafety.Matrix.At809.At809.execute M s809
  obtain ⟨s818,t813⟩ := PanelSafety.Pointwise.At813.At813.execute M s813
  obtain ⟨s823,t818⟩ := PanelSafety.Pointwise.At818.At818.execute M s818
  obtain ⟨s827,t823⟩ := PanelSafety.Repeats.Of535.At823.execute M s823
  obtain ⟨s832,t827⟩ := PanelSafety.Repeats.Of923.At827.execute M s827
  obtain ⟨s837,t832⟩ := PanelSafety.Pointwise.At832.At832.execute M s832
  exact ⟨s837, pin (t800.concat (t805.concat (t809.concat (t813.concat (t818.concat (t823.concat (t827.concat (t832)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From800
