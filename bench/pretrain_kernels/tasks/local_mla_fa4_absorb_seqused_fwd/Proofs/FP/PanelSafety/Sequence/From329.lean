import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At329
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At333
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At338
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of919
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of923
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At352
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of933
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of941
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From329
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s329 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 329 41) s329 t := by
  obtain ⟨s333,t329⟩ := PanelSafety.Matrix.At329.At329.execute M s329
  obtain ⟨s338,t333⟩ := PanelSafety.Pointwise.At333.At333.execute M s333
  obtain ⟨s343,t338⟩ := PanelSafety.Pointwise.At338.At338.execute M s338
  obtain ⟨s347,t343⟩ := PanelSafety.Repeats.Of919.At343.execute M s343
  obtain ⟨s352,t347⟩ := PanelSafety.Repeats.Of923.At347.execute M s347
  obtain ⟨s357,t352⟩ := PanelSafety.Pointwise.At352.At352.execute M s352
  obtain ⟨s365,t357⟩ := PanelSafety.Repeats.Of933.At357.execute M s357
  obtain ⟨s370,t365⟩ := PanelSafety.Repeats.Of941.At365.execute M s365
  exact ⟨s370, pin (t329.concat (t333.concat (t338.concat (t343.concat (t347.concat (t352.concat (t357.concat (t365)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From329
