import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateStem

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadWords

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_varlen_fwd
open local_mla_fa4_nonabsorb_varlen_fwd.CandidateSource (slice donorBody targetBody former limits names)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 18000000

private theorem joined {M : Algebra Word} {caps : RegionName → Nat}
    {code : List ComputeStmt} {s a t : State Word} (offset width remaining : Nat)
    (left : Trace M caps (slice code offset width) s a)
    (right : Trace M caps (slice code (offset + width) remaining) a t) :
    Trace M caps (slice code offset (width + remaining)) s t :=
  pin (left.concat right) (by simp only [slice, ← List.drop_drop, ← List.take_add])

private theorem project_at {s : State Word} (p : Prepared "candidate_" s) :
    Prepared "candidate_" (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) p.input,
    source_memory (names := names) (by decide +kernel) p.queryProjection,
    source_memory (names := names) (by decide +kernel) p.queryGain,
    source_memory (names := names) (by decide +kernel) p.queryHeads,
    source_memory (names := names) (by decide +kernel) p.keyProjection,
    source_memory (names := names) (by decide +kernel) p.keyGain,
    source_memory (names := names) (by decide +kernel) p.keyHeads,
    source_memory (names := names) (by decide +kernel) p.outputWeight⟩

structure Projected (s : State Word) : Prop where
  query : CandidateStem.QueryWords s
  rawKey : CandidateStem.RawKeyWords s
  normalized : CandidateStem.NormalizedKeys s
  headWeights : CandidateStem.HeadWeights s
  outputWeights : CandidateStem.OutputWeights s

attribute [local irreducible] relabel local_mla_fa4_nonabsorb_varlen_fwd.Kernels.candidate in
theorem project (rest : Algebra Word) (s : State Word)
    (input : Prepared "candidate_" s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 144 106) s t ∧ Projected t := by
  let A := backend rest
  let M := primitive rest
  have ready := project_at input
  obtain ⟨q, qRan, query⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.QueryRun.candidate M Bool.false
    (relabel names.symm s) ready
  obtain ⟨k, kRan, rawKey, normalized⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.KeyRun.candidate M Bool.false q
    (keep qRan (by decide +kernel) ready.input)
    (keep qRan (by decide +kernel) ready.keyProjection)
    (keep qRan (by decide +kernel) ready.keyGain)
  have qAct := CandidateSource.Query.transport A s q qRan
  have kAct := CandidateSource.Key.transport A (relabel names q) k ((relabel_inverse names.symm q).symm ▸ kRan)
  have projecting := joined 144 57 49 qAct kAct
  have matrices := qRan.concat kRan
  exact ⟨relabel names k, projecting,
    ⟨target_memory (names := names) (by decide +kernel) (keep kRan (by decide +kernel) query),
      target_memory (names := names) (by decide +kernel) rawKey,
      target_memory (names := names) (by decide +kernel) normalized,
      target_memory (names := names) (by decide +kernel) (keep matrices (by decide +kernel) ready.keyHeads),
      target_memory (names := names) (by decide +kernel) (keep matrices (by decide +kernel) ready.outputWeight)⟩⟩

#axiomsClean project

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadWords
