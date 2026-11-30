import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.SeparatedForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.PackedAdjointSource.Projections
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.PackedForward
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model rotaryOperand)
open PackedAdjointSource (names limits targetBody slice)
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
structure Ready (s : State Word) : Prop where
  packed : local_mla_fa4_te_rope_absorb_dx.CandidatePacked.Ready s
  heads : local_mla_fa4_te_rope_absorb_reuse_wgrad.CandidateAttention.heads (relabel names s)
  logs : local_mla_fa4_absorb_dx.CandidateGradientNormalizeWords.LogNormalizers s

theorem execute (rest : Algebra Word) (s : State Word) (early : local_mla_fa4_te_rope_absorb_dx.CandidateHeadInputs.Result s)
    (incoming : local_mla_fa4_te_rope_absorb_dx.ProjectionOperands.InputGradient s) :
    ∃ t, Trace (model rest) limits (slice targetBody 301 232) s (relabel names t) ∧ Ready t := by
  obtain ⟨b, attended, heads, logs⟩ := SeparatedForward.execute rest s early
  have data : local_mla_fa4_te_rope_absorb_dx.CandidateHeadInputs.Result (relabel names.symm b) :=
    ⟨⟨source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) early.projected.query),
      source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) early.projected.latent),
      source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) early.projected.normalized),
      source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) early.projected.keyHeads),
      source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) early.projected.outputWeight)⟩,
      SeparatedForward.zeroAt (m := names) (by decide +kernel) (zero_keep attended (by decide +kernel) early.queryRotation),
      SeparatedForward.zeroAt (m := names) (by decide +kernel) (zero_keep attended (by decide +kernel) early.keyRotation)⟩
  have gradient : local_mla_fa4_te_rope_absorb_dx.ProjectionOperands.InputGradient (relabel names.symm b) :=
    source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) incoming)
  let cfg := local_mla_fa4_te_rope_nonabsorb_wgrad.Models.candidateSeed (rotaryOperand rest)
  obtain ⟨t, packed, ready⟩ := local_mla_fa4_te_rope_absorb_dx.CandidatePacked.afterRotation cfg _ data gradient
  have joined := PackedAdjointSource.Projections.transport (model rest) b t packed
  have last := keep joined (by decide +kernel) logs
  have logWords : local_mla_fa4_te_rope_absorb_dx.CandidateForward.LogSums t := by
    intro i fit
    have eqn := relabel_mem names t "candidate_vcat_6" i
    have atPort : names.regions "candidate_vcat_6" = "candidate_vcat_3" := by decide +kernel
    rw [atPort] at eqn
    exact eqn.symm.trans (last i fit)
  exact ⟨t, pin (attended.concat joined) (by rfl), ⟨ready, keep joined (by decide +kernel) heads,
    local_mla_fa4_absorb_dx.CandidateGradientNormalizeWords.normalizers t logWords⟩⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.PackedForward
