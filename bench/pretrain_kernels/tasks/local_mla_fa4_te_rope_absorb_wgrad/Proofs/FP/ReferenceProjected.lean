import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.PreparationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightProjectionSource.Initial
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightProjectionSource.OutputCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightProjectionSource.Mask
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightProjectionSource.KeyCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightProjectionSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightProjectionSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.ReferenceAngleSource.Angles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalTrigRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.ReferenceProjected
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.OriginalProjection (Projected)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 16000000

private abbrev p := WeightProjectionSource.names
private abbrev g := ReferenceAngleSource.names
private abbrev body := Kernels.original.surfaceBody
private abbrev part (i n : Nat) := (body.drop i).take n
private abbrev caps := WitnessInput.bounds
abbrev backend := local_mla_fa4_te_rope_nonabsorb_wgrad.Models.referenceBackend
private abbrev seed := local_mla_fa4_te_rope_nonabsorb_wgrad.Models.referenceDonor

private theorem agreement (rest : Algebra Word) :
    model (PreparationWords.operandModel (seed rest)) = backend rest :=
  (PreparationWords.backend_agreement _).trans (local_mla_fa4_te_rope_nonabsorb_wgrad.Models.reference_donor _)

private theorem angles (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) caps (part 75 69) s t ∧ local_mla_fa4_te_rope_absorb_fwd.OriginalTrigRun.Values t := by
  let cfg := withKeyWidth (withSincos (local_mla_fa4_te_rope_nonabsorb_wgrad.Models.referenceSeed rest))
  obtain ⟨a, first, origin⟩ := local_mla_fa4_te_rope_absorb_fwd.OriginalAngleRun.execute cfg (relabel g.symm s)
  obtain ⟨b, second, trig⟩ := local_mla_fa4_te_rope_absorb_fwd.OriginalTrigRun.execute cfg a origin
  have old : Trace (backend rest) ReferenceAngleSource.former
      (ReferenceAngleSource.slice ReferenceAngleSource.donorBody 80 69) (relabel g.symm s) b :=
    pin (first.concat second) (by rfl)
  exact ⟨_, ReferenceAngleSource.Angles.transport _ s b old,
    ⟨target_memory (names := g) (by decide +kernel) trig.cos,
     target_memory (names := g) (by decide +kernel) trig.sin⟩⟩

private theorem move {M : Algebra Word} {s t : State Word} {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (run : Trace M caps (part 75 69) (relabel p s) t)
    (skip : (part 75 69).all (avoids (p.regions r)) = Bool.true) (data : MemoryAs s r n words) :
    MemoryAs (relabel p.symm t) r n words :=
  source_memory (names := p) rfl (keep run skip (target_memory (names := p) rfl data))

private theorem moved {M : Algebra Word} {s t : State Word} (run : Trace M caps (part 75 69) (relabel p s) t)
    (data : PreparationWords.Early s) : PreparationWords.Early (relabel p.symm t) :=
  ⟨move run (by decide +kernel) data.tokens,
   move run (by decide +kernel) data.queryWeight,
   move run (by decide +kernel) data.queryGain,
   move run (by decide +kernel) data.queryHeads,
   move run (by decide +kernel) data.keyWeight,
   move run (by decide +kernel) data.keyGain,
   move run (by decide +kernel) data.outputWeight,
   move run (by decide +kernel) data.rawKey⟩

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (backend rest) caps (body.take 272) (job.initial WitnessInput.sample) t ∧
      Projected t ∧ local_mla_fa4_te_rope_absorb_fwd.OriginalTrigRun.Values t := by
  let s := job.initial WitnessInput.sample
  let M := backend rest
  have inputs : Inputs s := by constructor <;> (intro i hi; rw [Invocation.initial_mem]; rfl)
  have data : Inputs (relabel p.symm s) :=
    ⟨source_memory (names := p) (by decide +kernel) inputs.wq,
     source_memory (names := p) (by decide +kernel) inputs.gq,
     source_memory (names := p) (by decide +kernel) inputs.projQ,
     source_memory (names := p) (by decide +kernel) inputs.wk,
     source_memory (names := p) (by decide +kernel) inputs.gk,
     source_memory (names := p) (by decide +kernel) inputs.projK,
     source_memory (names := p) (by decide +kernel) inputs.wo,
     source_memory (names := p) (by decide +kernel) inputs.tokens⟩
  obtain ⟨a, first, early⟩ := PreparationWords.initial (seed rest) (relabel p.symm s) data
  rw [agreement rest] at first
  have initial : Trace M caps (part 0 75) s (relabel p a) := by
    open WeightProjectionSource in
      exact pin (transfer M _ _ s a (join Initial.correspondence OutputCast.correspondence)
        (FP.AbsorbCandidateBounds.append (Initial.bounded M) (OutputCast.bounded M)) first) (by rfl)
  obtain ⟨b, trigTrace, trig⟩ := angles rest (relabel p a)
  obtain ⟨c, late, prepared, mask⟩ := PreparationWords.afterAngles (seed rest) (relabel p.symm b) (moved trigTrace early)
  obtain ⟨t, projection, heads⟩ := ProjectionWords.execute (seed rest) c prepared
  rw [agreement rest] at late projection
  have layout : WeightProjectionSource.slice WeightProjectionSource.donorBody 89 57 ++
      WeightProjectionSource.slice WeightProjectionSource.donorBody 146 57 =
      WeightProjectionSource.slice WeightProjectionSource.donorBody 89 114 := rfl
  have projected : Trace M caps (part 144 128) b (relabel p t) := by
    open WeightProjectionSource in
      have bound := FP.AbsorbCandidateBounds.append (Query.bounded M) (Key.bounded M)
      have block := join Query.correspondence Key.correspondence
      have inside : Trace M former (slice donorBody 89 57 ++ slice donorBody 146 57) c t :=
        pin projection layout.symm
      exact pin (transfer M _ _ b t (join (join Mask.correspondence KeyCast.correspondence) block)
        (FP.AbsorbCandidateBounds.append (FP.AbsorbCandidateBounds.append (Mask.bounded M) (KeyCast.bounded M)) bound)
        (late.concat inside)) (by rfl)
  exact ⟨_, pin (initial.concat (trigTrace.concat projected)) (by rfl),
    ⟨target_memory (names := p) (by decide +kernel) (keep projection (by decide +kernel) mask),
     target_memory (names := p) (by decide +kernel) heads.query,
     target_memory (names := p) (by decide +kernel) heads.latent,
     target_memory (names := p) (by decide +kernel) heads.keyValue,
     target_memory (names := p) (by decide +kernel) (keep projection (by decide +kernel) prepared.outputWeight)⟩,
    ⟨keep projected (by decide +kernel) trig.cos, keep projected (by decide +kernel) trig.sin⟩⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.ReferenceProjected
