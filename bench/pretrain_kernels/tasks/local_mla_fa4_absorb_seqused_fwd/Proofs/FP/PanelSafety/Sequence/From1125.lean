import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of549
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of557
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of562
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of567
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of955
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of575
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of579
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of584
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From1125
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s1125 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 1125 46) s1125 t := by
  obtain ⟨s1133,t1125⟩ := PanelSafety.Repeats.Of549.At1125.execute M s1125
  obtain ⟨s1138,t1133⟩ := PanelSafety.Repeats.Of557.At1133.execute M s1133
  obtain ⟨s1143,t1138⟩ := PanelSafety.Repeats.Of562.At1138.execute M s1138
  obtain ⟨s1147,t1143⟩ := PanelSafety.Repeats.Of567.At1143.execute M s1143
  obtain ⟨s1151,t1147⟩ := PanelSafety.Repeats.Of955.At1147.execute M s1147
  obtain ⟨s1155,t1151⟩ := PanelSafety.Repeats.Of575.At1151.execute M s1151
  obtain ⟨s1160,t1155⟩ := PanelSafety.Repeats.Of579.At1155.execute M s1155
  obtain ⟨s1171,t1160⟩ := PanelSafety.Repeats.Of584.At1160.execute M s1160
  exact ⟨s1171, pin (t1125.concat (t1133.concat (t1138.concat (t1143.concat (t1147.concat (t1151.concat (t1155.concat (t1160)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From1125
