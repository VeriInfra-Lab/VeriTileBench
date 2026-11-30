import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.CandidateSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ScoreAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.QueryAndScatter
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.SinkAttentionSource.Later
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.SinkAttentionSource.Earlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.AdjointScatterSource.LaterQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.AdjointScatterSource.EarlierQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.AdjointScatterSource.LaterScatters
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.AdjointScatterSource.Join

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.CandidateJoins
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp queryWord keyWord one16 sixteen16 sixteen32 inverse16 headLane headLane32 witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input Prepared)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 14000000

open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_hd256_nonabsorb_dx.CandidateArithmetic (backend backwardRest backward_model)
private abbrev caps := WitnessInput.bounds
private abbrev body := Kernels.candidate.surfaceBody
private abbrev slice (start count : Nat) := (body.drop start).take count

private theorem fromPoint {rest : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    (work : Trace (local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateBackward.backend (backwardRest rest)) caps c s t) :
    Trace (backend rest) caps c s t :=
  Eq.mp (congrArg (fun M => Trace M caps c s t) (backward_model rest)) work

private theorem later (rest : Algebra Word) (s : State Word)
    (weights : local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateProbabilityCasts.Weights s "candidate_vto_copy_29")
    (prob : MemoryAs s "candidate_vsoftmax_1" 132096 local_mla_fa4_absorb_sink_dsink.CandidateNormalization.probabilityCell)
    (values : Zero16 s "candidate_vbmm_1" 524288)
    (upstream : Zero16 s "candidate_vmm_4" 524288)
    (query : MemoryAs s "candidate_vto_copy_26" 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))))
    (key : MemoryAs s "candidate_vto_copy_27" 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (backend rest) caps (slice 416 46) s t ∧ Zero16 t "candidate_vbmm_6" 262144 ∧
      Zero32 t "candidate_vbmm_8" 262144 ∧ Zero32 t "candidate_vbmm_9" 262144 := by
  let names := SinkAttentionSource.names
  let scatter := AdjointScatterSource.names
  obtain ⟨a, ra, v, k, delta⟩ := local_mla_fa4_hd256_nonabsorb_sink_wgrad.ScoreAdjoints.later (backwardRest rest) (relabel names.symm s)
    (source_memory (names := names) (source := "candidate_vto_copy_30") (by decide +kernel) weights)
    (source_memory (names := names) (source := "candidate_vsoftmax_1") (by decide +kernel) prob)
    (source_memory (names := names) (source := "candidate_vbmm_1") (by decide +kernel) values)
    (source_memory (names := names) (source := "candidate_vmm_4") (by decide +kernel) upstream)
    (source_memory (names := names) (source := "candidate_vto_copy_27") (by decide +kernel) query)
  have r1 := fromPoint (rest := rest) (SinkAttentionSource.Later.transport _ s a ra)
  let actual := relabel names a
  have scores : Zero32 actual "candidate_vmul_22" 131072 := (target_memory (names := names) (source := "candidate_vmul_22") (by decide +kernel) delta)
  obtain ⟨t, rt, q⟩ := local_mla_fa4_hd256_nonabsorb_dx.CandidateDerivatives.later_query rest (relabel scatter.symm actual)
    (source_memory (names := scatter) (source := "candidate_vmul_21") (by decide +kernel) scores) (source_memory (names := scatter) (source := "candidate_vto_copy_24") (by decide +kernel) (keep r1 (by decide +kernel) key))
  have r2 := AdjointScatterSource.LaterQuery.transport (backend rest) actual t rt
  exact ⟨_, pin (r1.concat r2) (by rfl),
    keep r2 (by decide +kernel) (target_memory (names := names) (source := "candidate_vbmm_6") (by decide +kernel) v),
    keep r2 (by decide +kernel) (target_memory (names := names) (source := "candidate_vbmm_8") (by decide +kernel) k),
    (target_memory (names := scatter) (source := "candidate_vbmm_9") (by decide +kernel) q)⟩

private theorem earlier (rest : Algebra Word) (s : State Word)
    (weights : local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateProbabilityCasts.Weights s "candidate_vto_copy_25")
    (prob : MemoryAs s "candidate_vsoftmax" 132096 local_mla_fa4_absorb_sink_dsink.CandidateNormalization.probabilityCell)
    (values : Zero16 s "candidate_vbmm_1" 524288)
    (upstream : Zero16 s "candidate_vmm_4" 524288)
    (query : MemoryAs s "candidate_vto_copy_22" 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0)))))
    (key : MemoryAs s "candidate_vto_copy_23" 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (backend rest) caps (slice 487 46) s t ∧ Zero16 t "candidate_vbmm_10" 262144 ∧
      Zero32 t "candidate_vbmm_12" 262144 ∧ Zero32 t "candidate_vbmm_13" 262144 := by
  let names := SinkAttentionSource.names
  let scatter := AdjointScatterSource.names
  obtain ⟨a, ra, v, k, delta⟩ := local_mla_fa4_hd256_nonabsorb_sink_wgrad.ScoreAdjoints.earlier (backwardRest rest) (relabel names.symm s)
    (source_memory (names := names) (source := "candidate_vto_copy_26") (by decide +kernel) weights)
    (source_memory (names := names) (source := "candidate_vsoftmax") (by decide +kernel) prob)
    (source_memory (names := names) (source := "candidate_vbmm_1") (by decide +kernel) values)
    (source_memory (names := names) (source := "candidate_vmm_4") (by decide +kernel) upstream)
    (source_memory (names := names) (source := "candidate_vto_copy_23") (by decide +kernel) query)
  have r1 := fromPoint (rest := rest) (SinkAttentionSource.Earlier.transport _ s a ra)
  let actual := relabel names a
  have scores : Zero32 actual "candidate_vmul_23" 131072 := (target_memory (names := names) (source := "candidate_vmul_23") (by decide +kernel) delta)
  obtain ⟨t, rt, q⟩ := local_mla_fa4_hd256_nonabsorb_dx.QueryAndScatter.earlier_query rest (relabel scatter.symm actual)
    (source_memory (names := scatter) (source := "candidate_vto_copy_21") (by decide +kernel) (keep r1 (by decide +kernel) key)) (source_memory (names := scatter) (source := "candidate_vmul_22") (by decide +kernel) scores)
  have r2 := AdjointScatterSource.EarlierQuery.transport (backend rest) actual t rt
  exact ⟨_, pin (r1.concat r2) (by rfl),
    keep r2 (by decide +kernel) (target_memory (names := names) (source := "candidate_vbmm_9") (by decide +kernel) v),
    keep r2 (by decide +kernel) (target_memory (names := names) (source := "candidate_vbmm_11") (by decide +kernel) k),
    (target_memory (names := scatter) (source := "candidate_vbmm_13") (by decide +kernel) q)⟩

structure Heads (s : State Word) : Prop where
  wide : ProjectionWords.Wide s
  value : Zero16 s "candidate_vadd_8" 524288
  key : Zero16 s "candidate_vadd_9" 524288
  query : Zero16 s "candidate_vadd_10" 524288

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (backend rest) caps (body.take 573) (job.initial WitnessInput.sample) t ∧ Heads t := by
  let names := AdjointScatterSource.names
  obtain ⟨s, initial, ready⟩ := CandidateSoftmax.execute (withBf16Add (backwardRest rest)) job
  have front := fromPoint (rest := rest) initial
  obtain ⟨a, ra, av, ak, aq⟩ := later rest s ready.laterWeights ready.later ready.wide.values ready.upstream
    ready.secondQuery ready.secondKey
  obtain ⟨b, rb, bv, bk, bq⟩ := local_mla_fa4_hd256_nonabsorb_dx.QueryAndScatter.placeLater rest (relabel names.symm a)
    (source_memory (names := names) (source := "candidate_vbmm_6") (by decide +kernel) av)
    (source_memory (names := names) (source := "candidate_vbmm_8") (by decide +kernel) ak)
    (source_memory (names := names) (source := "candidate_vbmm_9") (by decide +kernel) aq)
  have r2 := AdjointScatterSource.LaterScatters.transport (backend rest) a b rb
  let middle := relabel names b
  have first := ra.concat r2
  obtain ⟨c, rc, cv, ck, cq⟩ := earlier rest middle
    (keep first (by decide +kernel) ready.earlierWeights)
    (keep first (by decide +kernel) ready.earlier)
    (keep first (by decide +kernel) ready.wide.values)
    (keep first (by decide +kernel) ready.upstream)
    (keep first (by decide +kernel) ready.wide.firstQuery)
    (keep first (by decide +kernel) ready.wide.firstKey)
  obtain ⟨t, rt, v, k, q⟩ := local_mla_fa4_hd256_nonabsorb_dx.QueryAndScatter.placeEarlier rest (relabel names.symm c)
    (source_memory (names := names) (source := "candidate_vslice_backward") (target := "candidate_vslice_backward_1") (by decide +kernel) (keep rc (by decide +kernel) (target_memory (names := names) (source := "candidate_vslice_backward") (target := "candidate_vslice_backward_1") (by decide +kernel) bv)))
    (source_memory (names := names) (source := "candidate_vslice_backward_1") (target := "candidate_vslice_backward_2") (by decide +kernel) (keep rc (by decide +kernel) (target_memory (names := names) (source := "candidate_vslice_backward_1") (target := "candidate_vslice_backward_2") (by decide +kernel) bk)))
    (source_memory (names := names) (source := "candidate_vslice_backward_2") (target := "candidate_vslice_backward_3") (by decide +kernel) (keep rc (by decide +kernel) (target_memory (names := names) (source := "candidate_vslice_backward_2") (target := "candidate_vslice_backward_3") (by decide +kernel) bq)))
    (source_memory (names := names) (source := "candidate_vbmm_10") (by decide +kernel) cv)
    (source_memory (names := names) (source := "candidate_vbmm_12") (by decide +kernel) ck)
    (source_memory (names := names) (source := "candidate_vbmm_13") (by decide +kernel) cq)
  have r4 := AdjointScatterSource.Join.transport (backend rest) c t rt
  have tail := first.concat (rc.concat r4)
  exact ⟨_, pin (front.concat tail) (by rfl), FirstMaskReplay.carry tail ready.wide (by decide +kernel),
    (target_memory (names := names) (source := "candidate_vadd_8") (by decide +kernel) v),
    (target_memory (names := names) (source := "candidate_vadd_9") (by decide +kernel) k),
    (target_memory (names := names) (source := "candidate_vadd_10") (by decide +kernel) q)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.CandidateJoins
