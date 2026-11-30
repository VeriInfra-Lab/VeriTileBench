import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.AngleTableTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateProjected

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateHeadInputs
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
private abbrev body := local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev part (i n : Nat) := (body.drop i).take n
private abbrev caps := local_mla_fa4_te_rope_absorb_fwd.BufferBounds.bounds
abbrev model (rest : Algebra Word) := backend (withKeyWidth rest)
structure Result (s : State Word) : Prop where
  projected : local_mla_fa4_te_rope_absorb_fwd.CandidateProjected.Result s
  queryRotation : ZeroMemory s "candidate_vadd_4" 131072
  keyRotation : ZeroMemory s "candidate_vadd_5" 16384

theorem rotate (rest : Algebra Word) (s : State Word) (data : local_mla_fa4_te_rope_absorb_fwd.CandidateProjected.Result s) :
    ∃ t, Trace (model rest) caps (part 186 115) s t ∧ Result t := by
  let width := withKeyWidth rest
  obtain ⟨a, tableTrace, table⟩ := local_mla_fa4_te_rope_nonabsorb_wgrad.StandardAngles.execute (withSincos width) s
  have angles : Trace (model rest) caps (part 186 25) s a := AngleTableTrace.transfer tableTrace
  obtain ⟨b, queryTrace, queryWord, saved⟩ := local_mla_fa4_te_rope_nonabsorb_wgrad.StandardRotary.query width a table
    (keep angles (by decide +kernel) data.query)
  have query : Trace (model rest) caps (part 211 45) a b := AngleTrace.query queryTrace
  obtain ⟨t, key, keyWord⟩ := KeyRotary.key width b saved
    (keep (angles.concat query) (by decide +kernel) data.latent)
  have ran : Trace (model rest) caps (part 186 115) s t :=
    pin (angles.concat (query.concat key)) (by rfl)
  exact ⟨t, ran, ⟨⟨keep ran (by decide +kernel) data.query, keep ran (by decide +kernel) data.latent,
    keep ran (by decide +kernel) data.normalized, keep ran (by decide +kernel) data.keyHeads,
    keep ran (by decide +kernel) data.outputWeight⟩, zero_keep key (by decide +kernel) queryWord, keyWord⟩⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model rest) caps (body.take 301) s t ∧ Result t := by
  obtain ⟨a, front, projected⟩ := local_mla_fa4_te_rope_absorb_fwd.CandidateProjected.execute (withSincos rest) s input
  have front : Trace (model rest) caps (body.take 186) s a := front
  obtain ⟨t, rotation, ports⟩ := rotate rest a projected
  exact ⟨t, pin (front.concat rotation) (by rfl), ports⟩
#axiomsClean rotate
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateHeadInputs
