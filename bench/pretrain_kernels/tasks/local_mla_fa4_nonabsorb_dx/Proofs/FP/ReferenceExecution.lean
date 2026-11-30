import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferencePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceDerivative
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceBridge
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceWrite

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open ReferenceTail (backend arithmeticState prefixModel derivativeModel derivative_backend)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 26000000

private abbrev body := Kernels.original.surfaceBody
private abbrev nan := bf (FP.Value.qNaN .bf16)

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds body s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, ra, scores⟩ := ReferencePrefix.execute (prefixModel rest) s
    input.input input.queryProjection input.queryGain input.queryHeads input.keyProjection
    input.keyGain input.keyHeads input.outputWeight
  obtain ⟨b, rb, dkey⟩ := ReferenceDerivative.execute (derivativeModel rest) a scores
  rw [derivative_backend] at rb
  obtain ⟨c, rc⟩ := ReferenceBridge.execute (arithmeticState rest) b (local_mla_fa4_nonabsorb_dx.ReferenceTail.sum_supported rest)
  have keyC : c.mem "vbmm_4" 0 = nan :=
    (preserved (backend rest) "vbmm_4" 0 _ (by decide +kernel) b c rc.ran).trans dkey
  obtain ⟨d, rd, joined⟩ := ReferenceJoin.execute rest c keyC
  obtain ⟨t, rt, observed⟩ := ReferenceWrite.execute rest d joined
  have middle := next 313 50 75 rb rc
  have beforeWrite := next 313 125 45 middle rd
  have tail := next 313 170 188 beforeWrite rt
  exact ⟨t, pin (concatenate_prefix (body := body) (offset := 313) (count := 358) ra tail) (by rfl),
    observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceExecution
