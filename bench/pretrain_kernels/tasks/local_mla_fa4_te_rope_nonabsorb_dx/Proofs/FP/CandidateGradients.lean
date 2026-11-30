import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePanels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateDense.LaterPlacement
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateDense.CombinePanels

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateGradients

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open local_mla_fa4_te_rope_nonabsorb_fwd
open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open DonorCandidateScores (at_wide)
open StandardPack (keep32)

noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 18000000

private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
private abbrev caps := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev slice (i n : Nat) := (body.drop i).take n
private abbrev profile (rest : Algebra Word) := primitive (withKeyWidth (Models.candidateSeed rest))

private theorem add_zero (rest : Algebra Word) (precision : Option ComputeDType) :
    (model (profile rest)).binary precision .bf16 .add (store16 plus16) (store16 plus16) = store16 plus16 := by
  change store16 (FP.add .ieeeValue plus16 plus16) = _
  exact congrArg store16 (by decide +kernel)

private theorem placing (rest : Algebra Word) (s : State Word)
    (values : Zero16 s "candidate_vbmm_8" 131072) (keys : Zero32 s "candidate_vbmm_10" 196608)
    (queries : Zero32 s "candidate_vbmm_11" 196608) :
    ∃ t, Trace (Models.candidateBackend rest) caps (slice 472 25) s t ∧
      Zero16 t "candidate_vslice_backward" 262144 ∧ Zero16 t "candidate_vslice_backward_1" 393216 ∧
      Zero16 t "candidate_vslice_backward_2" 393216 := by
  let M := profile rest
  obtain ⟨a,r0,v⟩ := CandidateDense.Stage472.execute_zero M s values
  obtain ⟨b,r1,k⟩ := CandidateDense.Stage477.execute_zero M a (keep r0 (by decide +kernel) keys)
  obtain ⟨c,r2,k'⟩ := CandidateDense.Stage482.execute_zero M b k
  obtain ⟨d,r3,q⟩ := CandidateDense.Stage487.execute_zero M c
    (keep (r0.concat (r1.concat r2)) (by decide +kernel) queries)
  obtain ⟨t,r4,q'⟩ := CandidateDense.Stage492.execute_zero M d q
  have layout : slice 472 5 ++ (slice 477 5 ++ (slice 482 5 ++ (slice 487 5 ++ slice 492 5))) =
      slice 472 25 := rfl
  exact ⟨t,pin (r0.concat (r1.concat (r2.concat (r3.concat r4)))) layout,
    keep (r1.concat (r2.concat (r3.concat r4))) (by decide +kernel) v,
    keep (r3.concat r4) (by decide +kernel) k',q'⟩

structure Joined (s : State Word) : Prop where
  values : Zero16 s "candidate_vadd_8" 262144
  keys : Zero16 s "candidate_vadd_9" 393216
  queries : Zero16 s "candidate_vadd_10" 393216

private theorem join (rest : Algebra Word) (s : State Word)
    (lateValues : Zero16 s "candidate_vslice_backward" 262144)
    (lateKeys : Zero16 s "candidate_vslice_backward_1" 393216)
    (lateQueries : Zero16 s "candidate_vslice_backward_2" 393216)
    (values : Zero16 s "candidate_vbmm_12" 131072)
    (keys : Zero32 s "candidate_vbmm_14" 196608)
    (queries : Zero32 s "candidate_vbmm_15" 196608) :
    ∃ t, Trace (Models.candidateBackend rest) caps (slice 538 40) s t ∧ Joined t := by
  let M := profile rest
  obtain ⟨a,r0,v⟩ := CandidateDense.Stage538.execute_zero M s values
  obtain ⟨b,r1,allValues⟩ := CandidateDense.Stage543.execute_zero M a (add_zero rest)
    (keep r0 (by decide +kernel) lateValues) v
  have toB := r0.concat r1
  obtain ⟨c,r2,k⟩ := CandidateDense.Stage548.execute_zero M b (keep toB (by decide +kernel) keys)
  obtain ⟨d,r3,k'⟩ := CandidateDense.Stage553.execute_zero M c k
  have toD := toB.concat (r2.concat r3)
  obtain ⟨e,r4,allKeys⟩ := CandidateDense.Stage558.execute_zero M d (add_zero rest)
    (keep toD (by decide +kernel) lateKeys) k'
  have toE := toD.concat r4
  obtain ⟨f,r5,q⟩ := CandidateDense.Stage563.execute_zero M e (keep toE (by decide +kernel) queries)
  obtain ⟨g,r6,q'⟩ := CandidateDense.Stage568.execute_zero M f q
  have toG := toE.concat (r5.concat r6)
  obtain ⟨t,r7,allQueries⟩ := CandidateDense.Stage573.execute_zero M g (add_zero rest)
    (keep toG (by decide +kernel) lateQueries) q'
  have layout :
      slice 538 5 ++ (slice 543 5 ++ (slice 548 5 ++ (slice 553 5 ++
        (slice 558 5 ++ (slice 563 5 ++ (slice 568 5 ++ slice 573 5)))))) = slice 538 40 := rfl
  exact ⟨t,pin (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat r7))))))) layout,
    ⟨keep (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat r7))))) (by decide +kernel) allValues,
     keep (r5.concat (r6.concat r7)) (by decide +kernel) allKeys,allQueries⟩⟩

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : CandidateProjection.Inputs s)
    (upstream : Zero16 s "input1" 131072) :
    ∃ t, Trace (Models.candidateBackend rest) caps (body.take 578) s t ∧ Joined t := by
  obtain ⟨a,start,ready,loaded⟩ := CandidateAttention.execute rest s inputs upstream
  obtain ⟨b,later,lv,lk,lq⟩ := CandidatePanels.later rest a ready loaded
  obtain ⟨c,place,placedV,placedK,placedQ⟩ := placing rest b lv lk lq
  let names := CandidateAttention.names
  have placed := later.concat place
  obtain ⟨e,earlier,ev,ek,eq⟩ := CandidatePanels.earlier rest c
    (keep placed (by decide +kernel) (target_memory (names := names) (by decide +kernel) ready.earlierWeights))
    (keep placed (by decide +kernel) (target_memory (names := names) (by decide +kernel) ready.earlier))
    (keep32 placed (by decide +kernel) (at_wide (m := names) (by decide +kernel) ready.firstQuery))
    (keep placed (by decide +kernel) (target_memory (names := names) (by decide +kernel) ready.values))
    (keep placed (by decide +kernel) (target_memory (names := names) (by decide +kernel) ready.upstream))
    (keep32 placed (by decide +kernel) loaded.earlier)
  obtain ⟨t,combined,observed⟩ := join rest e
    (keep earlier (by decide +kernel) placedV) (keep earlier (by decide +kernel) placedK)
    (keep earlier (by decide +kernel) placedQ) ev ek eq
  have throughLater := concatenate_prefix (body := body) (offset := 431) (count := 41) start later
  have throughPlace := concatenate_prefix (body := body) (offset := 472) (count := 25) throughLater place
  have throughEarlier := concatenate_prefix (body := body) (offset := 497) (count := 41) throughPlace earlier
  exact ⟨t, concatenate_prefix (body := body) (offset := 538) (count := 40) throughEarlier combined, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateGradients
