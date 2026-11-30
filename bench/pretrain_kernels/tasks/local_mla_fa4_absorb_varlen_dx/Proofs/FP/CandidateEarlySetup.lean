import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateUpstream
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateScorePack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateKeyValue

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateEarlySetup

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open FullCandidateRotation (zero_keep finite_keep)
open CandidateScorePack (ScoreWords)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := BufferBounds.bounds

def Upstream (s : State Word) :=
  MemoryAs s "candidate_vmm_10" 131072 (fun _ => bf plus16)

structure Prepared (s : State Word) : Prop where
  projection : FullCandidateStem.Projected s
  query : ScoreWords s "candidate_vcat_7" Bool.true
  key : ScoreWords s "candidate_vcat_8" Bool.false
  values : MemoryAs s "candidate_vbmm_6" 131072 (fun _ => bf plus16)
  upstream : Upstream s

private theorem keep_projection {M : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    (ran : Trace M limits c s t) (data : FullCandidateStem.Projected s)
    (q : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vmm_1") = Bool.true)
    (k : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vmm_2") = Bool.true)
    (n : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_21") = Bool.true)
    (h : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_5") = Bool.true)
    (w : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_6") = Bool.true)
    (cos : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_14") = Bool.true)
    (sin : c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_15") = Bool.true)
    (saved : FullCandidateStem.savedRegions.all
      (fun r => c.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids r)) = Bool.true) :
    FullCandidateStem.Projected t :=
  ⟨keep ran q data.query, keep ran k data.latent, keep ran n data.normalized,
    keep ran h data.keyHeads, keep ran w data.outputWeight,
    finite_keep ran cos data.cosine, finite_keep ran sin data.sine,
    FullCandidateStem.keep_saved ran data.saved saved⟩

private theorem layout :
    CandidateUpstream.chunk ++ ((body.drop 328).take 4 ++ ((body.drop 332).take 4 ++
      ((body.drop 336).take 5 ++ (body.drop 341).take 5))) = (body.drop 320).take 26 := rfl

attribute [local irreducible] Kernels.candidate in
theorem afterPreparation (rest : Algebra Word) (a : State Word) (data : FullCandidateStem.Projected a)
    (gradient : MemoryAs a "input1" 65536 (fun _ => bf plus16))
    (qZero : ZeroMemory a "candidate_vcat_4" 65536) (kZero : ZeroMemory a "candidate_vcat_5" 8192) :
    ∃ t, Trace (backend rest) limits ((body.drop 320).take 26) a t ∧ Prepared t := by
  let base := primitive rest
  obtain ⟨b, upstream, g⟩ := CandidateUpstream.execute rest a
    gradient data.outputWeight
  obtain ⟨c, keyRun, key⟩ := CandidateKeyValue.Key.execute base b
    (keep upstream (by decide +kernel) data.normalized) (keep upstream (by decide +kernel) data.keyHeads)
  have firstDot := upstream.concat keyRun
  obtain ⟨d, valueRun, v⟩ := CandidateKeyValue.Value.execute base c
    (keep firstDot (by decide +kernel) data.normalized) (keep firstDot (by decide +kernel) data.keyHeads)
  have project := upstream.concat (keyRun.concat valueRun)
  obtain ⟨e, qRun, q⟩ := CandidateScorePack.Query.execute rest d
    (keep project (by decide +kernel) data.query) (zero_keep project (by decide +kernel) qZero)
  obtain ⟨t, kRun, k⟩ := CandidateScorePack.Key.execute rest e
    (keep (valueRun.concat qRun) (by decide +kernel) key)
    (zero_keep (project.concat qRun) (by decide +kernel) kZero)
  have intervening := upstream.concat (keyRun.concat (valueRun.concat (qRun.concat kRun)))
  have retained := keep_projection intervening data (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  refine ⟨t, pin intervening layout, ⟨retained, ?_, k, ?_, ?_⟩⟩
  · intro i live
    obtain ⟨w, cell, lane⟩ := q i live
    exact ⟨w, (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.preserved (backend rest)
      "candidate_vcat_7" i _ (by decide +kernel) e t kRun.ran).trans cell, lane⟩
  · exact keep (qRun.concat kRun) (by decide +kernel) v
  · exact keep (keyRun.concat (valueRun.concat (qRun.concat kRun))) (by decide +kernel) g

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits (body.take 346) s t ∧ Prepared t := by
  obtain ⟨a, first, data, qZero, kZero⟩ := FullCandidatePreparation.execute rest s input divisor
  obtain ⟨t, next, prepared⟩ := afterPreparation rest a data (keep first (by decide +kernel) gradient) qZero kZero
  exact ⟨t, concatenate_prefix (body := body) (offset := 320) (count := 26) first next, prepared⟩

#axiomsClean keep_projection
#axiomsClean afterPreparation
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateEarlySetup
