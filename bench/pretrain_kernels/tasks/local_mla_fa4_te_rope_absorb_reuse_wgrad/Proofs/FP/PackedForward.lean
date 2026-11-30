import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.PackedAdjointSource.Projections
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateReversePhase
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.PackedForward
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model rotaryOperand)
open PackedAdjointSource (names limits targetBody slice)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 15000000
private theorem at_zero {s : State Word} {a b : RegionName} {n : Nat} (same : names.regions b = a)
    (data : ZeroMemory s a n) : ZeroMemory (relabel names.symm s) b n := by
  intro i hi
  obtain ⟨sign, word⟩ := data i hi
  refine ⟨sign, ?_⟩
  change s.mem (names.regions b) i = _
  rw [same, word]

structure Ready (s : State Word) : Prop where
  packed : local_mla_fa4_te_rope_absorb_dx.CandidatePacked.Ready s
  heads : CandidateAttention.heads (relabel names s)
  logs : local_mla_fa4_absorb_dx.CandidateGradientNormalizeWords.LogNormalizers s

theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (incoming : local_mla_fa4_te_rope_absorb_dx.ProjectionOperands.InputGradient s) :
    ∃ t, Trace (model rest) limits (targetBody.take 533) s (relabel names t) ∧ Ready t := by
  obtain ⟨a, pre, early, query⟩ := PreparedRotations.execute rest s inputs
  obtain ⟨b, attended, heads, logs⟩ := CandidateAttention.execute rest a early query
  have data : local_mla_fa4_te_rope_absorb_dx.CandidateHeadInputs.Result (relabel names.symm b) :=
    ⟨⟨source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) early.query),
      source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) early.rawKey),
      source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) early.normalized),
      source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) early.keyHeads),
      source_memory (names := names) (by decide +kernel) (keep attended (by decide +kernel) early.outputWeight)⟩,
      at_zero (by decide +kernel) (zero_keep attended (by decide +kernel) early.q),
      at_zero (by decide +kernel) (zero_keep attended (by decide +kernel) early.k)⟩
  have gradient : local_mla_fa4_te_rope_absorb_dx.ProjectionOperands.InputGradient (relabel names.symm b) :=
    source_memory (names := names) (by decide +kernel) (keep (pre.concat attended) (by decide +kernel) incoming)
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
  exact ⟨t, pin (pre.concat (attended.concat joined)) (by rfl), ⟨ready, keep joined (by decide +kernel) heads,
    local_mla_fa4_absorb_dx.CandidateGradientNormalizeWords.normalizers t logWords⟩⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.PackedForward
