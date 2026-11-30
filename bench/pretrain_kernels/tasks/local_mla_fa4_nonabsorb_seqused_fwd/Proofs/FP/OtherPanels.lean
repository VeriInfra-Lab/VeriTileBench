import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From329
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From366
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From408
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From445
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From487
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From524
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From566
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From603
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From645
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From682
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From724
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From761
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From882
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From919
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From961
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.PanelSafety.Sequence.From998
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidatePreparation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.OtherPanels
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
theorem before_panel (rest : Algebra Word) (s329 : State Word) : ∃ t, Trace (machine rest) bounds (slice body 329 474) s329 t := by
  obtain ⟨s366,t329⟩ := PanelSafety.Sequence.From329.execute (base rest) s329
  obtain ⟨s408,t366⟩ := PanelSafety.Sequence.From366.execute (base rest) s366
  obtain ⟨s445,t408⟩ := PanelSafety.Sequence.From408.execute (base rest) s408
  obtain ⟨s487,t445⟩ := PanelSafety.Sequence.From445.execute (base rest) s445
  obtain ⟨s524,t487⟩ := PanelSafety.Sequence.From487.execute (base rest) s487
  obtain ⟨s566,t524⟩ := PanelSafety.Sequence.From524.execute (base rest) s524
  obtain ⟨s603,t566⟩ := PanelSafety.Sequence.From566.execute (base rest) s566
  obtain ⟨s645,t603⟩ := PanelSafety.Sequence.From603.execute (base rest) s603
  obtain ⟨s682,t645⟩ := PanelSafety.Sequence.From645.execute (base rest) s645
  obtain ⟨s724,t682⟩ := PanelSafety.Sequence.From682.execute (base rest) s682
  obtain ⟨s761,t724⟩ := PanelSafety.Sequence.From724.execute (base rest) s724
  obtain ⟨s803,t761⟩ := PanelSafety.Sequence.From761.execute (base rest) s761
  exact ⟨s803,pin (t329.concat (t366.concat (t408.concat (t445.concat (t487.concat (t524.concat (t566.concat (t603.concat (t645.concat (t682.concat (t724.concat (t761)))))))))))) (by rfl)⟩
#axiomsClean before_panel

theorem after_panel (rest : Algebra Word) (s882 : State Word) : ∃ t, Trace (machine rest) bounds (slice body 882 158) s882 t := by
  obtain ⟨s919,t882⟩ := PanelSafety.Sequence.From882.execute (base rest) s882
  obtain ⟨s961,t919⟩ := PanelSafety.Sequence.From919.execute (base rest) s919
  obtain ⟨s998,t961⟩ := PanelSafety.Sequence.From961.execute (base rest) s961
  obtain ⟨s1040,t998⟩ := PanelSafety.Sequence.From998.execute (base rest) s998
  exact ⟨s1040,pin (t882.concat (t919.concat (t961.concat (t998)))) (by rfl)⟩
#axiomsClean after_panel


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.OtherPanels
