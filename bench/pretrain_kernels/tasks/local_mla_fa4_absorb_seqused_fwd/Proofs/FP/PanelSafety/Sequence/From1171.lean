import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of595
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At1176
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of992
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of997
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From1171
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s1171 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 1171 22) s1171 t := by
  obtain ⟨s1176,t1171⟩ := PanelSafety.Repeats.Of595.At1171.execute M s1171
  obtain ⟨s1184,t1176⟩ := PanelSafety.Matrix.At1176.At1176.execute M s1176
  obtain ⟨s1189,t1184⟩ := PanelSafety.Repeats.Of992.At1184.execute M s1184
  obtain ⟨s1193,t1189⟩ := PanelSafety.Repeats.Of997.At1189.execute M s1189
  exact ⟨s1193, pin (t1171.concat (t1176.concat (t1184.concat (t1189)))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From1171
