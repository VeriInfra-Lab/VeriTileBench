import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of946
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of951
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of955
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of959
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of963
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of968
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of979
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At408
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From370
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s370 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 370 46) s370 t := by
  obtain ⟨s375,t370⟩ := PanelSafety.Repeats.Of946.At370.execute M s370
  obtain ⟨s379,t375⟩ := PanelSafety.Repeats.Of951.At375.execute M s375
  obtain ⟨s383,t379⟩ := PanelSafety.Repeats.Of955.At379.execute M s379
  obtain ⟨s387,t383⟩ := PanelSafety.Repeats.Of959.At383.execute M s383
  obtain ⟨s392,t387⟩ := PanelSafety.Repeats.Of963.At387.execute M s387
  obtain ⟨s403,t392⟩ := PanelSafety.Repeats.Of968.At392.execute M s392
  obtain ⟨s408,t403⟩ := PanelSafety.Repeats.Of979.At403.execute M s403
  obtain ⟨s416,t408⟩ := PanelSafety.Matrix.At408.At408.execute M s408
  exact ⟨s416, pin (t370.concat (t375.concat (t379.concat (t383.concat (t387.concat (t392.concat (t403.concat (t408)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From370
