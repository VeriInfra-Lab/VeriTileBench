import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceBackwardBridge
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceSoftmaxAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceTailScale
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceHeadDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceForwardSource.Narrow
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceProbabilities
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceAdjoints
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceValue
open ReferenceForwardSource (names limits targetBody slice)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 15000000

private theorem narrow (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) limits (slice targetBody 406 5) s t := by
  let x := relabel names.symm s
  let M := primitive rest
  let t := (Convert.evaluate M 131072 x).val
  have stage := pin (show Trace (backend rest) local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds
      (Convert.code 131072).surfaceBody x t from ⟨(Convert.evaluate M 131072 x).property,
      Convert.safe M 131072 x _ (by decide +kernel) (by decide) (by decide +kernel)⟩) Convert.source
  exact ⟨_, ReferenceForwardSource.Narrow.transport (backend rest) s t stage⟩

theorem execute (rest : Algebra Word) (s : State Word) (nan : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (backend rest) limits (slice targetBody 406 50) s t ∧ t.mem "vbmm_4" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, cast⟩ := narrow rest s
  have prob := (preserved (backend rest) "vsoftmax" 0 _ (by decide +kernel) s a cast.ran).trans nan
  obtain ⟨b, bridge, probB⟩ := ReferenceBackwardBridge.execute rest a prob
  obtain ⟨c, grad, derivative⟩ := ReferenceSoftmaxAdjoint.execute rest b probB
  obtain ⟨d, scale, weighted⟩ := ReferenceTailScale.execute rest c derivative
  obtain ⟨t, dot, word⟩ := ReferenceHeadDot.execute (primitive rest) d weighted
  exact ⟨t, pin (cast.concat (bridge.concat (grad.concat (scale.concat dot)))) (by rfl), word⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceAdjoints
