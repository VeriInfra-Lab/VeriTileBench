import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of524
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of844
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of532
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of536
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of541
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of552
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of557
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of877
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From998
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s998 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 998 42) s998 t := by
  obtain ⟨s1002,t998⟩ := PanelSafety.Repeats.Of524.At998.execute M s998
  obtain ⟨s1006,t1002⟩ := PanelSafety.Repeats.Of844.At1002.execute M s1002
  obtain ⟨s1010,t1006⟩ := PanelSafety.Repeats.Of532.At1006.execute M s1006
  obtain ⟨s1015,t1010⟩ := PanelSafety.Repeats.Of536.At1010.execute M s1010
  obtain ⟨s1026,t1015⟩ := PanelSafety.Repeats.Of541.At1015.execute M s1015
  obtain ⟨s1031,t1026⟩ := PanelSafety.Repeats.Of552.At1026.execute M s1026
  obtain ⟨s1035,t1031⟩ := PanelSafety.Repeats.Of557.At1031.execute M s1031
  obtain ⟨s1040,t1035⟩ := PanelSafety.Repeats.Of877.At1035.execute M s1035
  exact ⟨s1040, pin (t998.concat (t1002.concat (t1006.concat (t1010.concat (t1015.concat (t1026.concat (t1031.concat (t1035)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From998
