import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of549
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of557
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of562
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of567
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of955
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of575
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of579
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of584
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From837
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s837 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 837 46) s837 t := by
  obtain ⟨s845,t837⟩ := PanelSafety.Repeats.Of549.At837.execute M s837
  obtain ⟨s850,t845⟩ := PanelSafety.Repeats.Of557.At845.execute M s845
  obtain ⟨s855,t850⟩ := PanelSafety.Repeats.Of562.At850.execute M s850
  obtain ⟨s859,t855⟩ := PanelSafety.Repeats.Of567.At855.execute M s855
  obtain ⟨s863,t859⟩ := PanelSafety.Repeats.Of955.At859.execute M s859
  obtain ⟨s867,t863⟩ := PanelSafety.Repeats.Of575.At863.execute M s863
  obtain ⟨s872,t867⟩ := PanelSafety.Repeats.Of579.At867.execute M s867
  obtain ⟨s883,t872⟩ := PanelSafety.Repeats.Of584.At872.execute M s872
  exact ⟨s883, pin (t837.concat (t845.concat (t850.concat (t855.concat (t859.concat (t863.concat (t867.concat (t872)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From837
