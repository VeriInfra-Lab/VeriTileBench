import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From329
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From370
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From416
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From453
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From499
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From539
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From579
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From626
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From667
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From713
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From754
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From800
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From837
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From883
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From1001
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From1042
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From1088
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From1125
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From1171
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidatePreparation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.OtherPanels
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp model MemoryAs read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_cp_absorb_fwd.ProjectionSource (machine)
open local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords (base)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open BufferBounds (bounds)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 18500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
private abbrev body := Kernels.candidate.surfaceBody
theorem before_panel (rest : Algebra Word) (s329 : State Word) : ∃ t, Trace (machine rest) bounds (slice body 329 576) s329 t := by
  obtain ⟨s370,t329⟩ := PanelSafety.Sequence.From329.execute (base rest) s329
  obtain ⟨s416,t370⟩ := PanelSafety.Sequence.From370.execute (base rest) s370
  obtain ⟨s453,t416⟩ := PanelSafety.Sequence.From416.execute (base rest) s416
  obtain ⟨s499,t453⟩ := PanelSafety.Sequence.From453.execute (base rest) s453
  obtain ⟨s539,t499⟩ := PanelSafety.Sequence.From499.execute (base rest) s499
  obtain ⟨s579,t539⟩ := PanelSafety.Sequence.From539.execute (base rest) s539
  obtain ⟨s626,t579⟩ := PanelSafety.Sequence.From579.execute (base rest) s579
  obtain ⟨s667,t626⟩ := PanelSafety.Sequence.From626.execute (base rest) s626
  obtain ⟨s713,t667⟩ := PanelSafety.Sequence.From667.execute (base rest) s667
  obtain ⟨s754,t713⟩ := PanelSafety.Sequence.From713.execute (base rest) s713
  obtain ⟨s800,t754⟩ := PanelSafety.Sequence.From754.execute (base rest) s754
  obtain ⟨s837,t800⟩ := PanelSafety.Sequence.From800.execute (base rest) s800
  obtain ⟨s883,t837⟩ := PanelSafety.Sequence.From837.execute (base rest) s837
  obtain ⟨s905,t883⟩ := PanelSafety.Sequence.From883.execute (base rest) s883
  exact ⟨s905,pin (t329.concat (t370.concat (t416.concat (t453.concat (t499.concat (t539.concat (t579.concat (t626.concat (t667.concat (t713.concat (t754.concat (t800.concat (t837.concat (t883)))))))))))))) (by rfl)⟩
#axiomsClean before_panel

theorem after_panel (rest : Algebra Word) (s1001 : State Word) : ∃ t, Trace (machine rest) bounds (slice body 1001 192) s1001 t := by
  obtain ⟨s1042,t1001⟩ := PanelSafety.Sequence.From1001.execute (base rest) s1001
  obtain ⟨s1088,t1042⟩ := PanelSafety.Sequence.From1042.execute (base rest) s1042
  obtain ⟨s1125,t1088⟩ := PanelSafety.Sequence.From1088.execute (base rest) s1088
  obtain ⟨s1171,t1125⟩ := PanelSafety.Sequence.From1125.execute (base rest) s1125
  obtain ⟨s1193,t1171⟩ := PanelSafety.Sequence.From1171.execute (base rest) s1171
  exact ⟨s1193,pin (t1001.concat (t1042.concat (t1088.concat (t1125.concat (t1171))))) (by rfl)⟩
#axiomsClean after_panel


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.OtherPanels
