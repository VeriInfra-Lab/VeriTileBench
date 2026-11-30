import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of524
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of844
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of532
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of536
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of541
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of552
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of557
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of877
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From761
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s761 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 761 42) s761 t := by
  obtain ⟨s765,t761⟩ := PanelSafety.Repeats.Of524.At761.execute M s761
  obtain ⟨s769,t765⟩ := PanelSafety.Repeats.Of844.At765.execute M s765
  obtain ⟨s773,t769⟩ := PanelSafety.Repeats.Of532.At769.execute M s769
  obtain ⟨s778,t773⟩ := PanelSafety.Repeats.Of536.At773.execute M s773
  obtain ⟨s789,t778⟩ := PanelSafety.Repeats.Of541.At778.execute M s778
  obtain ⟨s794,t789⟩ := PanelSafety.Repeats.Of552.At789.execute M s789
  obtain ⟨s798,t794⟩ := PanelSafety.Repeats.Of557.At794.execute M s794
  obtain ⟨s803,t798⟩ := PanelSafety.Repeats.Of877.At798.execute M s798
  exact ⟨s803, pin (t761.concat (t765.concat (t769.concat (t773.concat (t778.concat (t789.concat (t794.concat (t798)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Sequence.From761
