import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAbsorptionBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotaryPacked
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.Candidate49MatrixStep

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAttentionInput

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Inputs)
open NormalizationWords (withKeyWidth)
open CandidateAbsorptionBinding (names)
open CandidateRotationCode
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 25000000

private abbrev surface := Kernels.candidate.surfaceBody
private abbrev restModel (rest : Algebra Word) := witnessRest (AngleWords.profile (withKeyWidth rest))
private abbrev backend (rest : Algebra Word) := ProjectionRun.backend (withKeyWidth rest)

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName}
    {code : List ComputeStmt} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word := by
  intro i hi
  exact (preserved M r i code readonly s t ran.ran).trans (data i hi)

private theorem transfer {names : Renaming} {s : State Word} {r r' : RegionName}
    {n : Nat} {word : Nat → Cell Word} (same : names.regions r = r')
    (data : MemoryAs s r n word) : MemoryAs (relabel names s) r' n word := by
  intro i hi
  rw [← same, relabel_mem]
  exact data i hi

private theorem exact_trace {M : Algebra Word} {s t : State Word} {a b : List ComputeStmt}
    (ran : Trace M bounds a s t) (same : a = b) : Trace M bounds b s t := same ▸ ran

private theorem rotations {rest : Algebra Word} {p : State Word}
    (projected : CandidateProjected.Result p)
    (angles : CandidateAngles.OriginLanes p "candidate_vmul_18" (fun _ => zero32)) :
    ∃ t, Trace (backend rest) bounds ((surface.drop 211).take 90) p t ∧
      CandidateProjected.Result t ∧
      MemoryAs t "candidate_vadd_4" 1024 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vadd_5" 128 (fun _ => bf plus16) := by
  obtain ⟨q, qr, outputQuery⟩ := CandidateRotationRun.query rest p angles projected.query
  have angleKey : CandidateAngles.OriginLanes q "candidate_vmul_18" (fun _ => zero32) := by
    intro i
    exact (preserved (backend rest) "candidate_vmul_18" i.val _ (by decide +kernel) p q qr.ran).trans (angles i)
  obtain ⟨t, kr, outputKey⟩ := CandidateRotationRun.key rest q angleKey
    (keep qr (by decide +kernel) projected.latent)
  have source : ((surface.drop 211).take 45) ++ ((surface.drop 256).take 45) =
      (surface.drop 211).take 90 := by
    simpa only [List.drop_drop] using (List.take_add (l := surface.drop 211) (i := 45) (j := 45)).symm
  have ran := exact_trace (qr.concat kr) source
  exact ⟨t, ran, ⟨keep ran (by decide +kernel) projected.query,
    keep ran (by decide +kernel) projected.latent, keep ran (by decide +kernel) projected.normalized,
    keep ran (by decide +kernel) projected.keyHeads, keep ran (by decide +kernel) projected.outputWeight⟩,
    keep kr (by decide +kernel) outputQuery, outputKey⟩

private theorem absorb (rest : Algebra Word) (s : State Word) (projected : CandidateProjected.Result s) :
    ∃ t, Trace (backend rest) bounds ((surface.drop 301).take 4) s t ∧
      MemoryAs t "candidate_vbmm_2" 1048576 AbsorbedQuery.outputWord := by
  let M := restModel rest
  let originalLimits := RegisterRenaming.sourceBounds names bounds
  obtain ⟨finished, donor, words, _⟩ := AbsorbedQuery.execute M originalLimits (relabel names.symm s)
    (transfer (by decide +kernel) projected.query) (transfer (by decide +kernel) projected.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ran := CandidateAbsorptionBinding.bind.transfer (backend rest) bounds s finished donor.ran donor.safe
  exact ⟨relabel names finished, ⟨ran.1, ran.2⟩, transfer (by decide +kernel) words⟩

structure Result (s : State Word) : Prop where
  query : CandidateRotaryPacked.QueryOrigin s
  key : MemoryAs s "candidate_vto_copy_29" 64 (fun _ => fp zero32)
  absorbed : MemoryAs s "candidate_vbmm_2" 1048576 AbsorbedQuery.outputWord
  projected : CandidateProjected.Result s

private theorem slice_pair (body : List ComputeStmt) (offset first next : Nat) :
    (body.drop offset).take first ++ (body.drop (offset + first)).take next =
      (body.drop offset).take (first + next) := by
  simpa only [List.drop_drop, Nat.add_comm first offset] using
    (List.take_add (l := body.drop offset) (i := first) (j := next)).symm

attribute [local irreducible] QueryPack.evaluate KeyPack.evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) bounds (surface.take 315) s t ∧ Result t := by
  let M := restModel rest
  obtain ⟨a, seed, projected, angle⟩ := CandidateRotarySeed.execute rest s input
  obtain ⟨b, rot, projectedInput, query, key⟩ := rotations (rest := rest) projected angle
  obtain ⟨c, absorbed, absorbedWords⟩ := absorb rest b projectedInput
  let d := (QueryPack.evaluate M 65536 c).val
  let t := (KeyPack.evaluate M 8192 d).val
  have queryRan := exact_trace (QueryPack.trace M 65536 c bounds (by decide)
    (by decide +kernel) (by decide +kernel)) QueryPack.source
  have keyRan := exact_trace (KeyPack.trace M 8192 d bounds (by decide)
    (by decide +kernel) (by decide +kernel)) KeyPack.source
  have queryWords := CandidateRotaryPacked.query M 65536 c (by decide)
    (keep absorbed (by decide +kernel) query)
  have keyWords := CandidateRotaryPacked.key M 8192 d (by decide)
    (keep (absorbed.concat queryRan) (by decide +kernel) key)
  have tailRan := absorbed.concat (queryRan.concat keyRan)
  have tailSource :
      ((surface.drop 301).take 4) ++ (((surface.drop 305).take 5) ++
      ((surface.drop 310).take 5)) = (surface.drop 301).take 14 := by
    rw [show ((surface.drop 305).take 5) ++ ((surface.drop 310).take 5) =
          (surface.drop 305).take 10 from slice_pair surface 305 5 5,
        show ((surface.drop 301).take 4) ++ ((surface.drop 305).take 10) =
          (surface.drop 301).take 14 from slice_pair surface 301 4 10]
  have tail := exact_trace tailRan tailSource
  have postSeedSource : ((surface.drop 211).take 90) ++ ((surface.drop 301).take 14) =
      (surface.drop 211).take 104 := slice_pair surface 211 90 14
  have fullSource : surface.take 211 ++ (surface.drop 211).take 104 = surface.take 315 :=
    (List.take_add (l := surface) (i := 211) (j := 104)).symm
  refine ⟨t, exact_trace (seed.concat (exact_trace (rot.concat tail) postSeedSource)) fullSource,
    ⟨?_, keyWords, keep (queryRan.concat keyRan) (by decide +kernel) absorbedWords, ?_⟩⟩
  · intro head lane
    exact (preserved (backend rest) "candidate_vto_copy_28" (head.val * 8192 + lane.val)
      _ (by decide +kernel) d t keyRan.ran).trans (queryWords head lane)
  · exact ⟨keep tail (by decide +kernel) projectedInput.query,
      keep tail (by decide +kernel) projectedInput.latent,
      keep tail (by decide +kernel) projectedInput.normalized,
      keep tail (by decide +kernel) projectedInput.keyHeads,
      keep tail (by decide +kernel) projectedInput.outputWeight⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAttentionInput
