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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.QueryAndScatter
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


open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp headLane32)
theorem earlier_query (rest : Algebra Word) (s : State Word) (key : MemoryAs s "candidate_vto_copy_21" 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0)))))
    (delta : Zero32 s "candidate_vmul_22" 131072) :
    ∃ t, Trace (backend rest) limits (slice 489 4) s t ∧ Zero32 t "candidate_vbmm_13" 262144 := by
  let n := EarlierQuerySource.names
  obtain ⟨t, old, word⟩ := CandidateDerivatives.later_query rest (relabel n.symm s)
    (source_memory (names := n) (source := "candidate_vmul_21") (by decide +kernel) delta)
    (source_memory (names := n) (source := "candidate_vto_copy_24") (by decide +kernel) key)
  exact ⟨_, EarlierQuerySource.Query.transport (backend rest) s t old,
    target_memory (names := n) (source := "candidate_vbmm_9") (by decide +kernel) word⟩


theorem placeLater (rest : Algebra Word) (s : State Word)
    (value : Zero16 s "candidate_vbmm_6" 262144) (key : Zero32 s "candidate_vbmm_8" 262144)
    (query : Zero32 s "candidate_vbmm_9" 262144) :
    ∃ t, Trace (backend rest) limits (slice 427 25) s t ∧ Zero16 t "candidate_vslice_backward" 524288 ∧
      Zero16 t "candidate_vslice_backward_1" 524288 ∧ Zero16 t "candidate_vslice_backward_2" 524288 := by
  let typed := withBf16Add (backwardRest rest)
  obtain ⟨a, ra, v, k⟩ := CandidateDerivatives.later_scatter rest s value key
  obtain ⟨b, rb, narrow⟩ := CandidatePointwise.NarrowLaterQuery.execute typed a (keep ra (by decide +kernel) query)
  have r2 := configured (rest := rest) rb
  obtain ⟨t, rc, q⟩ := CandidatePointwise.PlaceLaterQuery.execute typed b narrow
  have r3 := configured (rest := rest) rc
  have afterA := r2.concat r3
  exact ⟨t, pin (ra.concat afterA) (by rfl), keep afterA (by decide +kernel) v, keep afterA (by decide +kernel) k, q⟩

theorem placeEarlier (rest : Algebra Word) (s : State Word)
    (vl : Zero16 s "candidate_vslice_backward" 524288) (kl : Zero16 s "candidate_vslice_backward_1" 524288)
    (ql : Zero16 s "candidate_vslice_backward_2" 524288)
    (ve : Zero16 s "candidate_vbmm_10" 262144) (ke : Zero32 s "candidate_vbmm_12" 262144)
    (qe : Zero32 s "candidate_vbmm_13" 262144) :
    ∃ t, Trace (backend rest) limits (slice 493 40) s t ∧ Zero16 t "candidate_vadd_8" 524288 ∧
      Zero16 t "candidate_vadd_9" 524288 ∧ Zero16 t "candidate_vadd_10" 524288 := by
  let cfg := backwardRest rest
  let typed := withBf16Add cfg
  obtain ⟨a, ra, v, k⟩ := join_earlier rest s vl kl ve ke
  obtain ⟨b, rb, n⟩ := CandidatePointwise.NarrowEarlierQuery.execute typed a (keep ra (by decide +kernel) qe)
  have r2 := configured (rest := rest) rb
  obtain ⟨c, rc, placed⟩ := CandidatePointwise.PlaceEarlierQuery.execute typed b n
  have r3 := configured (rest := rest) rc
  obtain ⟨t, rd, q⟩ := CandidatePointwise.JoinQuery.execute cfg c
    (keep (ra.concat (r2.concat r3)) (by decide +kernel) ql) placed
  have r4 := configured (rest := rest) rd
  have afterA := r2.concat (r3.concat r4)
  exact ⟨t, pin (ra.concat afterA) (by rfl), keep afterA (by decide +kernel) v, keep afterA (by decide +kernel) k, q⟩

#axiomsClean earlier_query
#axiomsClean placeLater
#axiomsClean placeEarlier
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.QueryAndScatter
