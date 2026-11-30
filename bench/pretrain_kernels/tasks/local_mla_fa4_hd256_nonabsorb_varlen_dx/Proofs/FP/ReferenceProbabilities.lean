import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ReferenceExecution
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceProbabilities
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp oldCausalWord)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos cosine_finite sine_finite)
open local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile)
open local_mla_fa4_absorb_varlen_fwd.ReferenceTrigonometry (narrow cosine sine)
open local_mla_fa4_hd256_nonabsorb_varlen_fwd
open local_mla_fa4_hd256_nonabsorb_varlen_fwd.QueryHeadWords (HeadZeros)
noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 16000000
abbrev machine (rest : Algebra Word) := backend (GeometryBackend.geometricInput rest)
private abbrev limits := ProjectionPrefix.bounds
private abbrev body := local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.original.surfaceBody
private abbrev part (i n : Nat) := (body.drop i).take n
abbrev Cos (s : State Word) := MemoryAs s "vto_copy_14" 32 (fun _ => bf (narrow cosine))
abbrev Sin (s : State Word) := MemoryAs s "vto_copy_15" 32 (fun _ => bf (narrow sine))
abbrev Mask (s : State Word) := MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))

private theorem preserve_head_zeros {M : Algebra Word} {a b : State Word} {code : List ComputeStmt}
    {r : RegionName} {stride lanes : Nat} (walk : Trace M limits code a b)
    (frame : code.all (avoids r) = Bool.true) (input : HeadZeros a r stride lanes) :
    HeadZeros b r stride lanes := by
  intro head lane
  obtain ⟨sign, word⟩ := input head lane
  exact ⟨sign, (preserved M r _ code frame a b walk.ran).trans word⟩

private theorem project (rest : Algebra Word) (a : State Word) (prepared : ProjectionPrefix.Prepared "" a)
    (cos : Cos a) (sin : Sin a) (mask : Mask a) :
    ∃ t, Trace (machine rest) limits (part 182 106) a t ∧ ProjectionStem.Projected "" t ∧ Cos t ∧ Sin t ∧ Mask t := by
  let M := GeometryBackend.geometricInput rest
  obtain ⟨b, query, queryWords⟩ := QueryProjection.original M a prepared
  have carried : ProjectionPrefix.Prepared "" b :=
    ⟨keep query (by decide +kernel) prepared.tokens, keep query (by decide +kernel) prepared.queryWeights,
     keep query (by decide +kernel) prepared.queryNorm, keep query (by decide +kernel) prepared.queryHeads,
     keep query (by decide +kernel) prepared.keyWeights, keep query (by decide +kernel) prepared.keyNorm,
     keep query (by decide +kernel) prepared.keyHeads, keep query (by decide +kernel) prepared.outputWeights⟩
  obtain ⟨t, key, raw, norm⟩ := KeyNormalization.original M b carried
  have tail := query.concat key
  exact ⟨t, pin tail (by rfl), ⟨keep key (by decide +kernel) queryWords, raw, norm,
    keep key (by decide +kernel) carried.keyHeads, keep key (by decide +kernel) carried.outputWeights⟩,
    keep tail (by decide +kernel) cos, keep tail (by decide +kernel) sin, keep tail (by decide +kernel) mask⟩

private theorem rotate (rest : Algebra Word) (a : State Word) (projected : ProjectionStem.Projected "" a)
    (c : Cos a) (w : Sin a) (mask : Mask a) :
    ∃ t, Trace (machine rest) limits (part 288 78) a t ∧ RotaryStem.Reference t := by
  let M := GeometryBackend.geometricInput rest
  let cw := narrow cosine
  let sw := narrow sine
  have cosFinite (_ : Nat) (_ : True) : ∃ sign magnitude, cw.decode = .finite sign magnitude :=
    cosine_finite (q := 0) (by decide +kernel)
  have sinFinite (_ : Nat) (_ : True) : ∃ sign magnitude, sw.decode = .finite sign magnitude :=
    sine_finite (q := 0) (by decide +kernel)
  obtain ⟨b, headDot, _, headWords⟩ := ReferenceKeyHeads.execute (primitive M) limits a
    projected.keyNorm projected.keyHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨k, rotateQuery, qZero, _⟩ := QueryHeadRun.Query.execute M b
    (keep headDot (by decide +kernel) projected.query) (fun _ => cw) (fun _ => sw)
    (keep headDot (by decide +kernel) c) (keep headDot (by decide +kernel) w)
    (fun i _ => cosFinite i trivial) (fun i _ => sinFinite i trivial)
  have both := headDot.concat rotateQuery
  obtain ⟨t, rotateKey, kZero⟩ := RotaryExecution.originalKey M k
    (keep both (by decide +kernel) (fun i h => projected.key i (by omega : i < 40960)))
    (fun _ => cw) (fun _ => sw) (keep both (by decide +kernel) c) (keep both (by decide +kernel) w)
    (fun i _ => cosFinite i trivial) (fun i _ => sinFinite i trivial)
  have tail := both.concat rotateKey
  exact ⟨t, pin tail (by rfl), ⟨keep tail (by decide +kernel) projected.query,
    keep (rotateQuery.concat rotateKey) (by decide +kernel) headWords,
    preserve_head_zeros rotateKey (by decide +kernel) qZero, kZero,
    keep tail (by decide +kernel) projected.output, keep tail (by decide +kernel) mask⟩⟩

private theorem scores (rest : Algebra Word) (a : State Word) (data : RotaryStem.Reference a) :
    ∃ t, Trace (machine rest) limits (part 366 40) a t ∧ MemoryAs t "vsoftmax" 128 (fun _ => fp nan32) := by
  let M := GeometryBackend.geometricInput rest
  let A := primitive M
  have queryRotary : local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords.ZeroMemory a "vcat_4" 64 := by
    intro i inside
    simpa using data.queryRotated (0 : Fin 8) ⟨i, inside⟩
  have query : MemoryAs a "vmm_1" 192 QueryProjection.values :=
    fun i inside => data.query i (by omega)
  have key : MemoryAs a "vmm_3" 192 RotaryStem.referenceHeads :=
    fun i inside => data.keyHeads i (by omega)
  obtain ⟨b, pack, firstQ, firstK⟩ := ReferenceHeadConcat.execute A a query key queryRotary data.keyRotated
  obtain ⟨c, score, firstScore⟩ := ReferenceScore.execute A b limits firstQ firstK
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨d, logits, weights⟩ := ReferenceLogits.execute (profile (withSincos M)) c firstScore
    (keep (pack.concat score) (by decide +kernel) data.mask)
  have attention := pack.concat (score.concat logits)
  exact ⟨d, pin attention (by rfl), weights⟩

theorem afterPreparation (rest : Algebra Word) (s : State Word) (prepared : ProjectionPrefix.Prepared "" s)
    (cos : Cos s) (sin : Sin s) (mask : Mask s) :
    ∃ t, Trace (machine rest) limits (part 182 224) s t ∧ MemoryAs t "vsoftmax" 128 (fun _ => fp nan32) := by
  obtain ⟨a, proj, fields, c, w, guard⟩ := project rest s prepared cos sin mask
  obtain ⟨b, rot, heads⟩ := rotate rest a fields c w guard
  obtain ⟨t, attn, probabilities⟩ := scores rest b heads
  exact ⟨t, pin (proj.concat (rot.concat attn)) (by rfl), probabilities⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (machine rest) limits (body.take 406) s t ∧ MemoryAs t "vsoftmax" 128 (fun _ => fp nan32) := by
  obtain ⟨a, first, prepared, c, w, guard⟩ := ReferencePrefix.execute rest s input
  obtain ⟨t, last, probs⟩ := afterPreparation rest a prepared c w guard
  exact ⟨t, pin (first.concat last) (by rfl), probs⟩

#axiomsClean afterPreparation
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceProbabilities
