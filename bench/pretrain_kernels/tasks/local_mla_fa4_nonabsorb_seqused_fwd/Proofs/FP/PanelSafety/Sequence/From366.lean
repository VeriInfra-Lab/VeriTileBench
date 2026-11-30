import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of840
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of844
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of848
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of852
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of857
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of868
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of873
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of877
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From366
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s366 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 366 42) s366 t := by
  obtain ⟨s370,t366⟩ := PanelSafety.Repeats.Of840.At366.execute M s366
  obtain ⟨s374,t370⟩ := PanelSafety.Repeats.Of844.At370.execute M s370
  obtain ⟨s378,t374⟩ := PanelSafety.Repeats.Of848.At374.execute M s374
  obtain ⟨s383,t378⟩ := PanelSafety.Repeats.Of852.At378.execute M s378
  obtain ⟨s394,t383⟩ := PanelSafety.Repeats.Of857.At383.execute M s383
  obtain ⟨s399,t394⟩ := PanelSafety.Repeats.Of868.At394.execute M s394
  obtain ⟨s403,t399⟩ := PanelSafety.Repeats.Of873.At399.execute M s399
  obtain ⟨s408,t403⟩ := PanelSafety.Repeats.Of877.At403.execute M s403
  exact ⟨s408, pin (t366.concat (t370.concat (t374.concat (t378.concat (t383.concat (t394.concat (t399.concat (t403)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From366
