import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.DonorReversePanel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateLaterReverseSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateEarlierReverseSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateLaterQueryAdjointWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateEarlierQueryAdjointWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidatePanels

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_nonabsorb_wgrad
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open DonorCandidateScores (at_wide)
open StandardPack (Head32 keep32)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

private abbrev bounds := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
private abbrev slice (i n : Nat) := (body.drop i).take n
private abbrev fromAttention := CandidateAttention.names

private theorem rebase {source target : RegionName} {names : Renaming} {s : State Word} {n : Nat}
    {values : Nat → Cell Word} (before : fromAttention.regions source = target)
    (after : names.regions source = target)
    (read : VeriTile.Triton.FP.NonAbsorbWideScore.MemoryAs s source n values) :
    VeriTile.Triton.FP.NonAbsorbWideScore.MemoryAs (relabel names.symm (relabel fromAttention s)) source n values :=
  source_memory (names := names) after (target_memory (names := fromAttention) before read)

private theorem rebase_wide {source target : RegionName} {names : Renaming} {s : State Word}
    (before : fromAttention.regions source = target) (after : names.regions source = target)
    (read : Head32 s source 196608 Bool.true) : Head32 (relabel names.symm (relabel fromAttention s)) source 196608 Bool.true :=
  at_wide (m := names.symm) (names.regions.symm_apply_eq.mpr after.symm) (at_wide (m := fromAttention) before read)

private theorem key_ready {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat}
    (ran : Trace M bounds code s t) (safe : code.all (avoids r) = Bool.true)
    (data : Head32 s r n Bool.false) : Head32 t r n Bool.false :=
  keep32 ran safe data

attribute [local irreducible] relabel in
theorem later (rest : Algebra Word) (s : State Word) (ready : DonorCandidateProbabilities.Ready s)
    (keys : CandidateKeyReadback.Keys (relabel fromAttention s)) :
    ∃ t, Trace (Models.candidateBackend rest) bounds (slice 431 41) (relabel fromAttention s) t ∧
      Zero16 t "candidate_vbmm_8" 131072 ∧ Zero32 t "candidate_vbmm_10" 196608 ∧
      Zero32 t "candidate_vbmm_11" 196608 := by
  let names := CandidateLaterReverseSource.names
  let cfg := Models.candidateDonor rest
  let M := primitive (withKeyWidth (Models.candidateSeed rest))
  let start := relabel fromAttention s
  obtain ⟨a, ran, values, keyGrad, scores⟩ := DonorReversePanel.reverse cfg .later (relabel names.symm start)
    (rebase (target := "candidate_vto_copy_33") (by decide +kernel) (by decide +kernel) ready.laterWeights)
    (rebase (target := "candidate_vsoftmax_1") (by decide +kernel) (by decide +kernel) ready.later)
    (rebase_wide (target := "candidate_vto_copy_31") (by decide +kernel) (by decide +kernel) ready.secondQuery)
    (rebase (target := "candidate_vbmm_3") (by decide +kernel) (by decide +kernel) ready.values)
    (rebase (target := "candidate_vmm_4") (by decide +kernel) (by decide +kernel) ready.upstream)
  rw [Models.candidate_donor rest] at ran
  have checked := CandidateLaterReverseSource.execute (Models.candidateBackend rest) start a ran
  obtain ⟨t, qRun, query⟩ := CandidateLaterQueryAdjoint.execute_zero M (relabel names a)
    (target_memory (names := names) (by decide +kernel) scores)
    (key_ready checked (by decide +kernel) keys.later)
  have layout : slice 431 37 ++ slice 468 4 = slice 431 41 := rfl
  exact ⟨t, pin (checked.concat qRun) layout,
    keep qRun (by decide +kernel) (target_memory (names := names) (by decide +kernel) values),
    keep qRun (by decide +kernel) (target_memory (names := names) (by decide +kernel) keyGrad),query⟩

attribute [local irreducible] relabel in
theorem earlier (rest : Algebra Word) (s : State Word)
    (weights : VeriTile.Triton.FP.NonAbsorbWideScore.MemoryAs s "candidate_vto_copy_30" 131072
      CandidateProbabilityWords.narrowed)
    (prob : DonorCandidateProbabilities.Probability s "candidate_vsoftmax")
    (queries : Head32 s "candidate_vto_copy_28" 196608 Bool.true)
    (values : Zero16 s "candidate_vbmm_3" 262144)
    (upstream : Zero16 s "candidate_vmm_4" 262144)
    (keys : Head32 s "candidate_vto_copy_29" 196608 Bool.false) :
    ∃ t, Trace (Models.candidateBackend rest) bounds (slice 497 41) s t ∧
      Zero16 t "candidate_vbmm_12" 131072 ∧ Zero32 t "candidate_vbmm_14" 196608 ∧
      Zero32 t "candidate_vbmm_15" 196608 := by
  let names := CandidateEarlierReverseSource.names
  let cfg := Models.candidateDonor rest
  let M := primitive (withKeyWidth (Models.candidateSeed rest))
  obtain ⟨a, ran, valuesGrad, keyGrad, scores⟩ := DonorReversePanel.reverse cfg .earlier (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) weights)
    (source_memory (names := names) (by decide +kernel) prob)
    (at_wide (m := names.symm) (by decide +kernel) queries)
    (source_memory (names := names) (by decide +kernel) values)
    (source_memory (names := names) (by decide +kernel) upstream)
  rw [Models.candidate_donor rest] at ran
  have checked := CandidateEarlierReverseSource.execute (Models.candidateBackend rest) s a ran
  obtain ⟨t,qRun,query⟩ := CandidateEarlierQueryAdjoint.execute_zero M (relabel names a)
    (target_memory (names := names) (by decide +kernel) scores)
    (key_ready checked (by decide +kernel) keys)
  have layout : slice 497 37 ++ slice 534 4 = slice 497 41 := rfl
  exact ⟨t, pin (checked.concat qRun) layout,
    keep qRun (by decide +kernel) (target_memory (names := names) (by decide +kernel) valuesGrad),
    keep qRun (by decide +kernel) (target_memory (names := names) (by decide +kernel) keyGrad),query⟩

#axiomsClean later
#axiomsClean earlier

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidatePanels
