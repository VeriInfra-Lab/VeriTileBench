import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of923
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At544
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At549
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At557
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At562
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At567
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Repeats.Of955
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Pointwise.At575
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From539
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
theorem execute (M : Algebra Word) (s539 : State Word) : ∃ t, Trace (model M) BufferBounds.bounds (slice Kernels.candidate.surfaceBody 539 40) s539 t := by
  obtain ⟨s544,t539⟩ := PanelSafety.Repeats.Of923.At539.execute M s539
  obtain ⟨s549,t544⟩ := PanelSafety.Pointwise.At544.At544.execute M s544
  obtain ⟨s557,t549⟩ := PanelSafety.Matrix.At549.At549.execute M s549
  obtain ⟨s562,t557⟩ := PanelSafety.Pointwise.At557.At557.execute M s557
  obtain ⟨s567,t562⟩ := PanelSafety.Pointwise.At562.At562.execute M s562
  obtain ⟨s571,t567⟩ := PanelSafety.Pointwise.At567.At567.execute M s567
  obtain ⟨s575,t571⟩ := PanelSafety.Repeats.Of955.At571.execute M s571
  obtain ⟨s579,t575⟩ := PanelSafety.Pointwise.At575.At575.execute M s575
  exact ⟨s579, pin (t539.concat (t544.concat (t549.concat (t557.concat (t562.concat (t567.concat (t571.concat (t575)))))))) (by rfl)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Sequence.From539
