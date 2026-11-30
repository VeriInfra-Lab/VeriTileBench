import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidatePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.FullRotaryPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateScorePack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateRotationSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateSetupSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateSetupSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateSetupSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateEarlySetup

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateSetup

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared (zero_move)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 23000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

private theorem keep_scores {M : Algebra Word} {c : List ComputeStmt} {s t : State Word}
    {r : RegionName} {query : Bool} (ran : Trace M caps c s t) (frame : c.all (avoids r) = Bool.true)
    (out : local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords s r query) :
    local_mla_fa4_absorb_varlen_dx.CandidateScorePack.ScoreWords t r query := by
  intro i live
  obtain ⟨word, read, lane⟩ := out i live
  exact ⟨word, (preserved M r i c frame s t ran.ran).trans read, lane⟩

private abbrev rotation := CandidateRotationSource.donor
private abbrev slice (offset count : Nat) := (rotation.drop offset).take count

private theorem rotationLayout :
    slice 186 30 ++ (slice 216 20 ++ (slice 236 25 ++ (slice 261 5 ++ (slice 266 20 ++ slice 286 25)))) =
      slice 186 125 := rfl

private theorem finishLayout :
    chunk 311 8 ++ (chunk 319 4 ++ (chunk 323 4 ++ (chunk 327 5 ++ chunk 332 5))) = chunk 311 26 := rfl

private theorem layout :
    body.take 186 ++ (chunk 186 30 ++ (chunk 216 20 ++ (chunk 236 25 ++
      (chunk 261 5 ++ (chunk 266 20 ++ (chunk 286 25 ++ chunk 311 26)))))) = body.take 337 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem finish (rest : Algebra Word) (s : State Word) (words : CandidateProjection.Result s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (q : ZeroMemory s "candidate_vadd_5" 65536) (k : ZeroMemory s "candidate_vadd_6" 8192) :
    ∃ t, Trace (backend rest) caps (chunk 311 26) s t ∧ CandidateScorePack.Ready t := by
  let M := backend rest
  let n := CandidateSetupSource.names
  obtain ⟨c, upstream, u⟩ := CandidateUpstream.execute rest (relabel n.symm s)
    (source_memory (names := n) rfl gradient)
    (source_memory (names := n) rfl words.outputWeight)
  have norm := source_memory (names := n) (source := "candidate_vto_copy_21") rfl words.normalized
  have heads := source_memory (names := n) (source := "candidate_vto_copy_5") rfl words.keyHeads
  obtain ⟨d, keyRun, key⟩ := CandidateKeyValue.Key.execute (primitive rest) c
    (keep upstream (by decide +kernel) norm) (keep upstream (by decide +kernel) heads)
  have through := upstream.concat keyRun
  obtain ⟨e, valRun, val⟩ := CandidateKeyValue.Value.execute (primitive rest) d
    (keep through (by decide +kernel) norm) (keep through (by decide +kernel) heads)
  let e' := relabel n e
  have up := CandidateSetupSource.Part1.execute M s c upstream
  have dotK := CandidateSetupSource.Part2.execute M (relabel n c) d ((relabel_inverse n.symm c).symm ▸ keyRun)
  have dotV := CandidateSetupSource.Part3.execute M (relabel n d) e ((relabel_inverse n.symm d).symm ▸ valRun)
  have dots := up.concat (dotK.concat dotV)
  obtain ⟨f, qPack, qw⟩ := CandidateScorePack.Query.execute rest e'
    (keep dots (by decide +kernel) words.query)
    (zero_keep dots (by decide +kernel) q)
  obtain ⟨t, kPack, kw⟩ := CandidateScorePack.Key.execute rest f
    (keep qPack (by decide +kernel) (target_memory (names := n) rfl (keep valRun (by decide +kernel) key)))
    (zero_keep (dots.concat qPack) (by decide +kernel) k)
  have last := qPack.concat kPack
  have run := up.concat (dotK.concat (dotV.concat last))
  exact ⟨t, pin run finishLayout, ⟨keep_scores kPack (by decide +kernel) qw, kw,
    keep last (by decide +kernel) (target_memory (names := n) rfl val),
    keep (dotK.concat (dotV.concat last)) (by decide +kernel) (target_memory (names := n) rfl u),
    keep (dots.concat last) (by decide +kernel) words.normalized⟩⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) caps (body.take 337) s t ∧ CandidateScorePack.Ready t := by
  let M := backend rest
  let rot := CandidateRotationSource.names
  obtain ⟨a, prep, words⟩ := CandidateProjection.execute rest s input divisor
  obtain ⟨b, rotary, q, k⟩ := FullRotaryPrefix.execute rest Bool.false (relabel rot.symm a)
    (source_memory (names := rot) rfl words.query) (source_memory (names := rot) rfl words.latent)
  obtain ⟨r1, d1, next⟩ := split (pin rotary rotationLayout.symm)
  obtain ⟨r2, d2, next⟩ := split next
  obtain ⟨r3, d3, next⟩ := split next
  obtain ⟨r4, d4, next⟩ := split next
  obtain ⟨r5, d5, d6⟩ := split next
  let b' := relabel rot b
  have first := CandidateRotationSource.Part1.execute M a r1 d1
  have second := CandidateRotationSource.Part2.execute M (relabel rot r1) r2 ((relabel_inverse rot.symm r1).symm ▸ d2)
  have third := CandidateRotationSource.Part3.execute M (relabel rot r2) r3 ((relabel_inverse rot.symm r2).symm ▸ d3)
  have fourth := CandidateRotationSource.Part4.execute M (relabel rot r3) r4 ((relabel_inverse rot.symm r3).symm ▸ d4)
  have fifth := CandidateRotationSource.Part5.execute M (relabel rot r4) r5 ((relabel_inverse rot.symm r4).symm ▸ d5)
  have sixth := CandidateRotationSource.Part6.execute M (relabel rot r5) b ((relabel_inverse rot.symm r5).symm ▸ d6)
  have rotationRun := first.concat (second.concat (third.concat (fourth.concat (fifth.concat sixth))))
  have saved : CandidateProjection.Result b' :=
    ⟨keep rotationRun (by decide +kernel) words.query, keep rotationRun (by decide +kernel) words.latent,
      keep rotationRun (by decide +kernel) words.normalized, keep rotationRun (by decide +kernel) words.keyHeads,
      keep rotationRun (by decide +kernel) words.outputWeight⟩
  obtain ⟨t, last, ready⟩ := finish rest b' saved
    (keep (prep.concat rotationRun) (by decide +kernel) gradient)
    (zero_move (p := rot) rfl q) (zero_move (p := rot) rfl k)
  exact ⟨t, pin (prep.concat (first.concat (second.concat (third.concat (fourth.concat
    (fifth.concat (sixth.concat last))))))) layout, ready⟩

#axiomsClean finish
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateSetup
