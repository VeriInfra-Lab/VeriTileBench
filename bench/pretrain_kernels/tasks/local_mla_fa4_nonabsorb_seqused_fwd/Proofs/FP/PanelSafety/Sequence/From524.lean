import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At524
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of844
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At532
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At536
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At541
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At552
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At557
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of877
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From524
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s524 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 524 42) s524 t := by
  obtain ⟨s528,t524⟩ := PanelSafety.Pointwise.At524.At524.execute M s524
  obtain ⟨s532,t528⟩ := PanelSafety.Repeats.Of844.At528.execute M s528
  obtain ⟨s536,t532⟩ := PanelSafety.Pointwise.At532.At532.execute M s532
  obtain ⟨s541,t536⟩ := PanelSafety.Pointwise.At536.At536.execute M s536
  obtain ⟨s552,t541⟩ := PanelSafety.Pointwise.At541.At541.execute M s541
  obtain ⟨s557,t552⟩ := PanelSafety.Pointwise.At552.At552.execute M s552
  obtain ⟨s561,t557⟩ := PanelSafety.Matrix.At557.At557.execute M s557
  obtain ⟨s566,t561⟩ := PanelSafety.Repeats.Of877.At561.execute M s561
  exact ⟨s566, pin (t524.concat (t528.concat (t532.concat (t536.concat (t541.concat (t552.concat (t557.concat (t561)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From524
