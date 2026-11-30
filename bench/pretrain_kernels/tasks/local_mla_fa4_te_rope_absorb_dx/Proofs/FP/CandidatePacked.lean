import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateHeadInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.ProjectionOperands
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.OutputProjectionSource.Project
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidatePackSource.Pack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidatePreparedSource.ProjectA
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidatePreparedSource.ProjectB
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidatePreparedSource.ProjectC
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidatePreparedSource.Angles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidatePreparedSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidatePreparedSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorCandidateScores

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidatePacked
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head16)
open local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateScores (at_query)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 17000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev part (i n : Nat) := (body.drop i).take n
private abbrev model := CandidateHeadInputs.model
private abbrev P (rest : Algebra Word) := primitive (withKeyWidth rest)
abbrev Gradient (s : State Word) := MemoryAs s "candidate_vmm_8" 262144 (fun _ => bf plus16)
abbrev Values (s : State Word) := MemoryAs s "candidate_vbmm_7" 262144 (fun _ => bf plus16)
abbrev Keys (s : State Word) := MemoryAs s "candidate_vbmm_6" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0))))
structure Ready (s : State Word) : Prop where
  query : Head16 s "candidate_vcat_3" 393216 Bool.true
  key : Head16 s "candidate_vcat_4" 393216 Bool.false
  gradient : Gradient s
  values : Values s
  projected : local_mla_fa4_te_rope_absorb_fwd.CandidateProjected.Result s

theorem prefixRun (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (model rest) caps (body.take 301) s t ∧ CandidateHeadInputs.Result t := by
  open CandidatePreparedSource in
    obtain ⟨t, ran, data⟩ := CandidateHeadInputs.execute rest s inputs
    have identity (x : State Word) : relabel names x = x := by cases x <;> rfl
    have before : relabel names.symm s = s := by cases s <;> rfl
    have split : slice donorBody 0 80 ++ (slice donorBody 80 65 ++ (slice donorBody 145 41 ++
        (slice donorBody 186 25 ++ (slice donorBody 211 45 ++ slice donorBody 256 45)))) = donorBody.take 301 := rfl
    have binding := join ProjectA.correspondence (join ProjectB.correspondence (join ProjectC.correspondence (join Angles.correspondence (join Query.correspondence (Key.correspondence)))))
    have space := FP.AbsorbCandidateBounds.append (ProjectA.bounded (model rest)) (FP.AbsorbCandidateBounds.append (ProjectB.bounded (model rest)) (FP.AbsorbCandidateBounds.append (ProjectC.bounded (model rest)) (FP.AbsorbCandidateBounds.append (Angles.bounded (model rest)) (FP.AbsorbCandidateBounds.append (Query.bounded (model rest)) ((Key.bounded (model rest)))))))
    have moved := transfer (model rest) _ _ s t binding space (before.symm ▸ pin ran split.symm)
    exact ⟨t, identity t ▸ pin moved (by rfl), data⟩

private theorem projections (rest : Algebra Word) (s : State Word)
    (early : CandidateHeadInputs.Result s) (incoming : ProjectionOperands.InputGradient s) :
    ∃ t, Trace (model rest) caps (part 301 16) s t ∧ Gradient t ∧ Keys t ∧ Values t := by
  let names := OutputProjectionSource.names
  obtain ⟨t, ran, gradient, keys, vals⟩ := ProjectionOperands.execute (P rest) (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) early.projected.normalized)
    (source_memory (names := names) (by decide +kernel) early.projected.keyHeads)
    (source_memory (names := names) (by decide +kernel) early.projected.outputWeight)
    (source_memory (names := names) (by decide +kernel) incoming)
  have keyWords : MemoryAs t "candidate_vbmm_4" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))) := by
    intro i h
    have lane : i % 1024 % 128 = i % 128 := by omega
    simpa only [local_mla_fa4_absorb_sink_dsink.CandidateKeyValue.Key.outputWord, lane] using keys i h
  exact ⟨_, OutputProjectionSource.Project.transport (model rest) s t ran,
    target_memory (names := names) (by decide +kernel) gradient,
    target_memory (names := names) (by decide +kernel) keyWords,
    target_memory (names := names) (by decide +kernel) vals⟩

private theorem at_zero {s : State Word} {name : Renaming} {a b : RegionName} {n : Nat}
    (same : name.regions a = b) (data : ZeroMemory s a n) : ZeroMemory (relabel name s) b n := by
  intro i hi
  obtain ⟨sign, word⟩ := data i hi
  exact ⟨sign, (same ▸ relabel_mem name s a i).trans word⟩

theorem afterRotation (rest : Algebra Word) (s : State Word) (early : CandidateHeadInputs.Result s)
    (upstream : ProjectionOperands.InputGradient s) :
    ∃ t, Trace (model rest) caps (part 301 26) s t ∧ Ready t := by
  obtain ⟨a, projected, grad, keys, vals⟩ := projections rest s early upstream
  let names := CandidatePackSource.names
  obtain ⟨b, packed, query, key⟩ := local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack.concat (P rest) (relabel names.symm a)
    (source_memory (names := names) (by decide +kernel) (keep projected (by decide +kernel) early.projected.query))
    (source_memory (names := names) (by decide +kernel) keys)
    (at_zero (name := names.symm) (by decide +kernel) (zero_keep projected (by decide +kernel) early.queryRotation))
    (at_zero (name := names.symm) (by decide +kernel) (zero_keep projected (by decide +kernel) early.keyRotation))
  have finish := CandidatePackSource.Pack.transport (model rest) a b packed
  have ran : Trace (model rest) caps (part 301 26) s (relabel names b) :=
    pin (projected.concat finish) (by rfl)
  exact ⟨_, ran, ⟨at_query (m := names) (by decide +kernel) query, at_query (m := names) (by decide +kernel) key,
    keep finish (by decide +kernel) grad, keep finish (by decide +kernel) vals,
    ⟨keep ran (by decide +kernel) early.projected.query,
     keep ran (by decide +kernel) early.projected.latent,
     keep ran (by decide +kernel) early.projected.normalized,
     keep ran (by decide +kernel) early.projected.keyHeads,
     keep ran (by decide +kernel) early.projected.outputWeight⟩⟩⟩

theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (upstream : ProjectionOperands.InputGradient s) :
    ∃ t, Trace (model rest) caps (body.take 327) s t ∧ Ready t := by
  obtain ⟨a, prefixTrace, data⟩ := prefixRun rest s inputs
  obtain ⟨t, tail, ready⟩ := afterRotation rest a data (keep prefixTrace (by decide +kernel) upstream)
  exact ⟨t, pin (prefixTrace.concat tail) (by rfl), ready⟩
#axiomsClean prefixRun
#axiomsClean afterRotation
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidatePacked
