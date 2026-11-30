import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At579
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At584
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At595
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At600
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of992
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of997
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At617
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At621
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From579
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s579 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 579 47) s579 t := by
  obtain ⟨s584,t579⟩ := PanelSafety.Pointwise.At579.At579.execute M s579
  obtain ⟨s595,t584⟩ := PanelSafety.Pointwise.At584.At584.execute M s584
  obtain ⟨s600,t595⟩ := PanelSafety.Pointwise.At595.At595.execute M s595
  obtain ⟨s608,t600⟩ := PanelSafety.Matrix.At600.At600.execute M s600
  obtain ⟨s613,t608⟩ := PanelSafety.Repeats.Of992.At608.execute M s608
  obtain ⟨s617,t613⟩ := PanelSafety.Repeats.Of997.At613.execute M s613
  obtain ⟨s621,t617⟩ := PanelSafety.Matrix.At617.At617.execute M s617
  obtain ⟨s626,t621⟩ := PanelSafety.Pointwise.At621.At621.execute M s621
  exact ⟨s626, pin (t579.concat (t584.concat (t595.concat (t600.concat (t608.concat (t613.concat (t617.concat (t621)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From579
