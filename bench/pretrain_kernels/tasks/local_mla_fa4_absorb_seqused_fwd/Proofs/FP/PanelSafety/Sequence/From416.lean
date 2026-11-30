import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of992
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of997
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At425
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At429
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At434
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At439
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of923
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At448
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From416
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s416 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 416 37) s416 t := by
  obtain ⟨s421,t416⟩ := PanelSafety.Repeats.Of992.At416.execute M s416
  obtain ⟨s425,t421⟩ := PanelSafety.Repeats.Of997.At421.execute M s421
  obtain ⟨s429,t425⟩ := PanelSafety.Matrix.At425.At425.execute M s425
  obtain ⟨s434,t429⟩ := PanelSafety.Pointwise.At429.At429.execute M s429
  obtain ⟨s439,t434⟩ := PanelSafety.Pointwise.At434.At434.execute M s434
  obtain ⟨s443,t439⟩ := PanelSafety.Matrix.At439.At439.execute M s439
  obtain ⟨s448,t443⟩ := PanelSafety.Repeats.Of923.At443.execute M s443
  obtain ⟨s453,t448⟩ := PanelSafety.Pointwise.At448.At448.execute M s448
  exact ⟨s453, pin (t416.concat (t421.concat (t425.concat (t429.concat (t434.concat (t439.concat (t443.concat (t448)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From416
