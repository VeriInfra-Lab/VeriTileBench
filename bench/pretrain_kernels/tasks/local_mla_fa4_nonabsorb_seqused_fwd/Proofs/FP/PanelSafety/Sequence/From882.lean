import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of803
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of807
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At890
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of816
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of821
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of431
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of436
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of440
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From882
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s882 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 882 37) s882 t := by
  obtain ⟨s886,t882⟩ := PanelSafety.Repeats.Of803.At882.execute M s882
  obtain ⟨s890,t886⟩ := PanelSafety.Repeats.Of807.At886.execute M s886
  obtain ⟨s895,t890⟩ := PanelSafety.Pointwise.At890.At890.execute M s890
  obtain ⟨s900,t895⟩ := PanelSafety.Repeats.Of816.At895.execute M s895
  obtain ⟨s905,t900⟩ := PanelSafety.Repeats.Of821.At900.execute M s900
  obtain ⟨s910,t905⟩ := PanelSafety.Repeats.Of431.At905.execute M s905
  obtain ⟨s914,t910⟩ := PanelSafety.Repeats.Of436.At910.execute M s910
  obtain ⟨s919,t914⟩ := PanelSafety.Repeats.Of440.At914.execute M s914
  exact ⟨s919, pin (t882.concat (t886.concat (t890.concat (t895.concat (t900.concat (t905.concat (t910.concat (t914)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From882
