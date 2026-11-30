import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of992
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of997
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At1097
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At1101
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At1106
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of535
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of923
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At1120
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From1088
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s1088 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 1088 37) s1088 t := by
  obtain ⟨s1093,t1088⟩ := PanelSafety.Repeats.Of992.At1088.execute M s1088
  obtain ⟨s1097,t1093⟩ := PanelSafety.Repeats.Of997.At1093.execute M s1093
  obtain ⟨s1101,t1097⟩ := PanelSafety.Matrix.At1097.At1097.execute M s1097
  obtain ⟨s1106,t1101⟩ := PanelSafety.Pointwise.At1101.At1101.execute M s1101
  obtain ⟨s1111,t1106⟩ := PanelSafety.Pointwise.At1106.At1106.execute M s1106
  obtain ⟨s1115,t1111⟩ := PanelSafety.Repeats.Of535.At1111.execute M s1111
  obtain ⟨s1120,t1115⟩ := PanelSafety.Repeats.Of923.At1115.execute M s1115
  obtain ⟨s1125,t1120⟩ := PanelSafety.Pointwise.At1120.At1120.execute M s1120
  exact ⟨s1125, pin (t1088.concat (t1093.concat (t1097.concat (t1101.concat (t1106.concat (t1111.concat (t1115.concat (t1120)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From1088
