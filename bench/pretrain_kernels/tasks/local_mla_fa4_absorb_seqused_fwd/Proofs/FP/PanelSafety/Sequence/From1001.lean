import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At1001
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At1005
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At1010
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of439
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of923
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At1024
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of453
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of461
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From1001
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s1001 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 1001 41) s1001 t := by
  obtain ⟨s1005,t1001⟩ := PanelSafety.Matrix.At1001.At1001.execute M s1001
  obtain ⟨s1010,t1005⟩ := PanelSafety.Pointwise.At1005.At1005.execute M s1005
  obtain ⟨s1015,t1010⟩ := PanelSafety.Pointwise.At1010.At1010.execute M s1010
  obtain ⟨s1019,t1015⟩ := PanelSafety.Repeats.Of439.At1015.execute M s1015
  obtain ⟨s1024,t1019⟩ := PanelSafety.Repeats.Of923.At1019.execute M s1019
  obtain ⟨s1029,t1024⟩ := PanelSafety.Pointwise.At1024.At1024.execute M s1024
  obtain ⟨s1037,t1029⟩ := PanelSafety.Repeats.Of453.At1029.execute M s1029
  obtain ⟨s1042,t1037⟩ := PanelSafety.Repeats.Of461.At1037.execute M s1037
  exact ⟨s1042, pin (t1001.concat (t1005.concat (t1010.concat (t1015.concat (t1019.concat (t1024.concat (t1029.concat (t1037)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From1001
