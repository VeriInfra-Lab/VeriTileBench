import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateDerivatives
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.EarlierScatterSource.ScatterAdd
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidatePointwise.NarrowLaterQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidatePointwise.PlaceLaterQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidatePointwise.NarrowEarlierQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidatePointwise.PlaceEarlierQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidatePointwise.JoinQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScatterValueEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.AddValue
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.NarrowKeyEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScatterKeyEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.AddKey

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateJoins
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep)
open CandidateProbabilities (Ready)
open CandidateDerivatives (carryReady)
open CandidateArithmetic (backend backwardRest dotRest forwardRest)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 10200000
private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private theorem configured {rest : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    (old : Trace (local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model (withBf16Add (backwardRest rest))) limits c s t) :
    Trace (backend rest) limits c s t :=
  Eq.mp (congrArg (fun M => Trace M limits c s t) (CandidateArithmetic.backward_model rest)) old

private theorem join_earlier (rest : Algebra Word) (s : State Word)
    (vl : Zero16 s "candidate_vslice_backward" 524288) (kl : Zero16 s "candidate_vslice_backward_1" 524288)
    (ve : Zero16 s "candidate_vbmm_10" 262144) (ke : Zero32 s "candidate_vbmm_12" 262144) :
    ∃ t, Trace (backend rest) limits (slice 493 25) s t ∧
      Zero16 t "candidate_vadd_8" 524288 ∧ Zero16 t "candidate_vadd_9" 524288 := by
  let nm := EarlierScatterSource.names
  let cfg := backwardRest rest
  let typed := withBf16Add cfg
  let seed := relabel nm.symm s
  obtain ⟨a, va, av⟩ := local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePointwise.ScatterValueEarlier.execute typed seed
    (source_memory (names := nm) (source := "candidate_vbmm_9") (by decide +kernel) ve)
  obtain ⟨b, vb, bv⟩ := local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePointwise.AddValue.execute cfg a
    (keep va (by decide +kernel) (source_memory (names := nm) (source := "candidate_vslice_backward_1") (by decide +kernel) vl)) av
  obtain ⟨c, kc, cw⟩ := local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePointwise.NarrowKeyEarlier.execute typed b
    (keep (va.concat vb) (by decide +kernel) (source_memory (names := nm) (source := "candidate_vbmm_11") (by decide +kernel) ke))
  obtain ⟨k, kd, kw⟩ := local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePointwise.ScatterKeyEarlier.execute typed c cw
  obtain ⟨t, kt, tw⟩ := local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePointwise.AddKey.execute cfg k
    (keep (va.concat (vb.concat (kc.concat kd))) (by decide +kernel)
      (source_memory (names := nm) (source := "candidate_vslice_backward_2") (by decide +kernel) kl)) kw
  have old : Trace (local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateBackward.backend cfg) EarlierScatterSource.former
      ((EarlierScatterSource.donorBody.drop 515).take 25) seed t :=
    pin (va.concat (vb.concat (kc.concat (kd.concat kt)))) (by rfl)
  have realRun := EarlierScatterSource.ScatterAdd.transport _ s t old
  exact ⟨_, configured realRun,
    target_memory (names := nm) (source := "candidate_vadd_8") (by decide +kernel)
      (keep (kc.concat (kd.concat kt)) (by decide +kernel) bv),
    target_memory (names := nm) (source := "candidate_vadd_9") (by decide +kernel) tw⟩

structure Joined (s : State Word) : Prop where
  saved : Ready s
  valueHead : Zero16 s "candidate_vadd_8" 524288
  keyHead : Zero16 s "candidate_vadd_9" 524288
  queryHead : Zero16 s "candidate_vadd_10" 524288

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (backend rest) limits (body.take 533) (job.initial WitnessInput.sample) t ∧ Joined t := by
  let cfg := backwardRest rest
  let typed := withBf16Add cfg
  obtain ⟨s0, raw, saved⟩ := CandidateProbabilities.execute (forwardRest rest) job
  have r0 : Trace (backend rest) limits (body.take 378) _ s0 :=
    Eq.mp (congrArg (fun M => Trace M limits (body.take 378) _ s0) (CandidateArithmetic.forward_model rest)) raw
  obtain ⟨a, r1, sens⟩ := CandidateDerivatives.upstream rest s0 saved
    (keep r0 (by decide +kernel) (WitnessInput.upstream job))
  have savedA := carryReady r1 (by decide +kernel) saved
  obtain ⟨b, r2, lv, lk, ld⟩ := CandidateDerivatives.later rest a savedA sens
  obtain ⟨c, r3, lq⟩ := CandidateDerivatives.later_query rest b ld
    (keep r2 (by decide +kernel) savedA.secondKey)
  obtain ⟨e, r4, pv, pk⟩ := CandidateDerivatives.later_scatter rest c
    (keep r3 (by decide +kernel) lv) (keep r3 (by decide +kernel) lk)
  obtain ⟨f, raw5, fquery⟩ := CandidatePointwise.NarrowLaterQuery.execute typed e (keep r4 (by decide +kernel) lq)
  have r5 := configured (rest := rest) raw5
  obtain ⟨g, raw6, pq⟩ := CandidatePointwise.PlaceLaterQuery.execute typed f fquery
  have r6 := configured (rest := rest) raw6
  have laterRun := r2.concat (r3.concat (r4.concat (r5.concat r6)))
  have savedG := carryReady laterRun (by decide +kernel) savedA
  obtain ⟨h, r7, ev, ek, ed⟩ := CandidateDerivatives.earlier rest g savedG (keep laterRun (by decide +kernel) sens)
  obtain ⟨i, r8, eqWord⟩ := CandidateDerivatives.earlier_query rest h (carryReady r7 (by decide +kernel) savedG) ed
  have toEarly := r5.concat (r6.concat (r7.concat r8))
  obtain ⟨j, r9, val, key⟩ := join_earlier rest i
    (keep toEarly (by decide +kernel) pv) (keep toEarly (by decide +kernel) pk)
    (keep r8 (by decide +kernel) ev) (keep r8 (by decide +kernel) ek)
  obtain ⟨k, raw10, narrowed⟩ := CandidatePointwise.NarrowEarlierQuery.execute typed j
    (keep r9 (by decide +kernel) eqWord)
  have r10 := configured (rest := rest) raw10
  obtain ⟨l, raw11, placed⟩ := CandidatePointwise.PlaceEarlierQuery.execute typed k narrowed
  have r11 := configured (rest := rest) raw11
  have afterG := r7.concat (r8.concat (r9.concat (r10.concat r11)))
  obtain ⟨t, raw12, query⟩ := CandidatePointwise.JoinQuery.execute cfg l
    (keep afterG (by decide +kernel) pq) placed
  have r12 := configured (rest := rest) raw12
  have earlierRun := afterG.concat r12
  have entire :=  r0.concat (r1.concat (laterRun.concat earlierRun))
  exact ⟨t, pin entire (by rfl), carryReady earlierRun (by decide +kernel) savedG,
    keep (r10.concat (r11.concat r12)) (by decide +kernel) val,
    keep (r10.concat (r11.concat r12)) (by decide +kernel) key, query⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateJoins
