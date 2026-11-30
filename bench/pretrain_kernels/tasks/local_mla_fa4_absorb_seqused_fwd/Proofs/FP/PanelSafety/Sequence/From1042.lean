import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of466
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of471
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of955
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of479
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of483
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of488
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of499
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At1080
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From1042
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s1042 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 1042 46) s1042 t := by
  obtain ⟨s1047,t1042⟩ := PanelSafety.Repeats.Of466.At1042.execute M s1042
  obtain ⟨s1051,t1047⟩ := PanelSafety.Repeats.Of471.At1047.execute M s1047
  obtain ⟨s1055,t1051⟩ := PanelSafety.Repeats.Of955.At1051.execute M s1051
  obtain ⟨s1059,t1055⟩ := PanelSafety.Repeats.Of479.At1055.execute M s1055
  obtain ⟨s1064,t1059⟩ := PanelSafety.Repeats.Of483.At1059.execute M s1059
  obtain ⟨s1075,t1064⟩ := PanelSafety.Repeats.Of488.At1064.execute M s1064
  obtain ⟨s1080,t1075⟩ := PanelSafety.Repeats.Of499.At1075.execute M s1075
  obtain ⟨s1088,t1080⟩ := PanelSafety.Matrix.At1080.At1080.execute M s1080
  exact ⟨s1088, pin (t1042.concat (t1047.concat (t1051.concat (t1055.concat (t1059.concat (t1064.concat (t1075.concat (t1080)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From1042
