import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidateProjections
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.OutputCastsSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.OutputCastsSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidateOutputCastSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidateOutputCastSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardHeadValues

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateCasts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_dx.CandidateGradientCastPass (port)
open local_mla_fa4_absorb_dx.CandidateGradientFirstCasts (Stage)
open local_mla_fa4_absorb_lseonly_dx
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open OutputCastsSource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 14000000

def offset : Sequence → Nat
  | .first => 488
  | .second => 597

def widePort (seq : Sequence) (stage : Stage) : RegionName :=
  OutputCastsSource.names.regions (port seq stage)

def headPort (seq : Sequence) : RegionName :=
  CandidateOutputCastSource.names.regions (port seq .output)

abbrev WideHead (s : State Word) (seq : Sequence) (stage : Stage) (query : Bool) :=
  MemoryAs s (widePort seq stage) 196608 (fun i => fp (headLane32 query (decide (i % 192 = 0))))

abbrev WideZero (s : State Word) (region : RegionName) :=
  MemoryAs s region 131072 (fun _ => fp zero32)

structure Ready (seq : Sequence) (s : State Word) : Prop where
  query : WideHead s seq .query Bool.true
  key : WideHead s seq .key Bool.false
  value : WideZero s (widePort seq .value)
  upstream : WideZero s (widePort seq .upstream)
  output : WideZero s (headPort seq)

attribute [local irreducible] relabel in
private theorem operands (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (data : CandidateProjections.Ready s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 20) s t ∧
      WideHead t seq .query Bool.true ∧ WideHead t seq .key Bool.false ∧
      WideZero t (widePort seq .value) ∧ WideZero t (widePort seq .upstream) := by
  let names := OutputCastsSource.names
  obtain ⟨t, ran, values⟩ := local_mla_fa4_absorb_lseonly_dx.CandidateCasts.numeric rest seq (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) data.query)
    (source_memory (names := names) (by decide +kernel) data.key)
    (source_memory (names := names) (by decide +kernel) data.value)
    (source_memory (names := names) (by decide +kernel) data.upstream)
  have trace : Trace (backend rest) limits (slice targetBody (offset seq) 20) s (relabel names t) := by
    cases seq
    · exact OutputCastsSource.First.transport (backend rest) s t ran
    · exact OutputCastsSource.Second.transport (backend rest) s t ran
  exact ⟨relabel names t, trace,
    target_memory (names := names) rfl values.query, target_memory (names := names) rfl values.key,
    target_memory (names := names) rfl values.values, target_memory (names := names) rfl values.upstream⟩

attribute [local irreducible] relabel in
private theorem attention (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (heads : ForwardHeadValues.Output s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq + 20) 5) s t ∧
      WideZero t (headPort seq) := by
  let names := CandidateOutputCastSource.names
  obtain ⟨t, ran, found⟩ := CandidateHeadCast.execute rest seq (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) heads)
  have trace : Trace (backend rest) limits (slice targetBody (offset seq + 20) 5) s (relabel names t) := by
    cases seq
    · exact CandidateOutputCastSource.First.transport (backend rest) s t ran
    · exact CandidateOutputCastSource.Second.transport (backend rest) s t ran
  exact ⟨relabel names t, trace, target_memory (names := names) rfl found⟩

private theorem layout (seq : Sequence) :
    slice targetBody (offset seq) 20 ++ slice targetBody (offset seq + 20) 5 =
      slice targetBody (offset seq) 25 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (data : CandidateProjections.Ready s) (heads : ForwardHeadValues.Output s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 25) s t ∧ Ready seq t := by
  obtain ⟨a, widened, q, k, v, u⟩ := operands rest seq s data
  obtain ⟨t, castHeads, h⟩ := attention rest seq a
    (keep widened (by cases seq <;> decide +kernel) heads)
  exact ⟨t, pin (widened.concat castHeads) (layout seq),
    ⟨keep castHeads (by cases seq <;> decide +kernel) q,
      keep castHeads (by cases seq <;> decide +kernel) k,
      keep castHeads (by cases seq <;> decide +kernel) v,
      keep castHeads (by cases seq <;> decide +kernel) u, h⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateCasts
