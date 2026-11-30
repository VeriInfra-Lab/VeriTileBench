import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.ReferenceProjected
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.ReferenceAngleSource.Rotate
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.ReferenceAngleSource.Score
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.ReferenceAttention
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model witnessRest bf fp headLane initialLatent)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.OriginalProjection (Projected)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_absorb_fwd.OriginalRotationCode
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 21000000
private abbrev caps := local_mla_fa4_te_rope_absorb_fwd.BufferBounds.bounds
private abbrev src := ReferenceAngleSource.donorBody
private abbrev part (i n : Nat) := (src.drop i).take n

attribute [local irreducible] QueryEvenDirect.evaluate QueryOddCross.evaluate QuerySubtract.evaluate QueryOddDirect.evaluate QueryEvenCross.evaluate QueryAdd.evaluate QueryPack.evaluate in
private theorem query (M : Algebra Word) (s : State Word)
    (projected : Projected s) (trig : OriginalTrigRun.Values s) :
    ∃ t, Trace (model M) caps (part 272 35) s t ∧ MemoryAs t "vcat_2" 64 (fun _ => bf plus16) := by
  let s1 := (QueryEvenDirect.evaluate M 65536 s).val
  have r0 : Trace (model M) caps (part 272 5) s s1 :=
    pin (QueryEvenDirect.trace M 65536 s caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) QueryEvenDirect.source
  have w0 := OriginalRotationWords.QueryEvenDirect M 65536 s (by decide) projected.query trig.cos
  let s2 := (QueryOddCross.evaluate M 65536 s1).val
  have r1 : Trace (model M) caps (part 277 5) s1 s2 :=
    pin (QueryOddCross.trace M 65536 s1 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) QueryOddCross.source
  have w1 := OriginalRotationWords.QueryOddCross M 65536 s1 (by decide) (keep r0 (by decide +kernel) projected.query) (keep r0 (by decide +kernel) trig.sin)
  let s3 := (QuerySubtract.evaluate M 65536 s2).val
  have r2 : Trace (model M) caps (part 282 5) s2 s3 :=
    pin (QuerySubtract.trace M 65536 s2 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) QuerySubtract.source
  have w2 := OriginalRotationWords.QuerySubtract M 65536 s2 (by decide) (keep r1 (by decide +kernel) w0) w1
  have before3 := r0.concat (r1.concat r2)
  let s4 := (QueryOddDirect.evaluate M 65536 s3).val
  have r3 : Trace (model M) caps (part 287 5) s3 s4 :=
    pin (QueryOddDirect.trace M 65536 s3 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) QueryOddDirect.source
  have w3 := OriginalRotationWords.QueryOddDirect M 65536 s3 (by decide) (keep before3 (by decide +kernel) projected.query) (keep before3 (by decide +kernel) trig.cos)
  have before4 := before3.concat r3
  let s5 := (QueryEvenCross.evaluate M 65536 s4).val
  have r4 : Trace (model M) caps (part 292 5) s4 s5 :=
    pin (QueryEvenCross.trace M 65536 s4 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) QueryEvenCross.source
  have w4 := OriginalRotationWords.QueryEvenCross M 65536 s4 (by decide) (keep before4 (by decide +kernel) projected.query) (keep before4 (by decide +kernel) trig.sin)
  let s6 := (QueryAdd.evaluate M 65536 s5).val
  have r5 : Trace (model M) caps (part 297 5) s5 s6 :=
    pin (QueryAdd.trace M 65536 s5 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) QueryAdd.source
  have w5 := OriginalRotationWords.QueryAdd M 65536 s5 (by decide) (keep r4 (by decide +kernel) w3) w4
  let s7 := (QueryPack.evaluate M 131072 s6).val
  have r6 : Trace (model M) caps (part 302 5) s6 s7 :=
    pin (QueryPack.trace M 131072 s6 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) QueryPack.source
  have w6 := OriginalRotationWords.QueryPack M 131072 s6 (by decide) (keep (r3.concat (r4.concat r5)) (by decide +kernel) w2) w5
  exact ⟨_, pin (before4.concat (r4.concat (r5.concat r6))) (by rfl), w6⟩

attribute [local irreducible] KeyEvenDirect.evaluate KeyOddCross.evaluate KeySubtract.evaluate KeyOddDirect.evaluate KeyEvenCross.evaluate KeyAdd.evaluate KeyPack.evaluate in
private theorem key (M : Algebra Word) (s : State Word)
    (projected : Projected s) (trig : OriginalTrigRun.Values s) :
    ∃ t, Trace (model M) caps (part 307 35) s t ∧ MemoryAs t "vcat_3" 64 (fun _ => bf plus16) := by
  let s1 := (KeyEvenDirect.evaluate M 8192 s).val
  have r0 : Trace (model M) caps (part 307 5) s s1 :=
    pin (KeyEvenDirect.trace M 8192 s caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) KeyEvenDirect.source
  have w0 := OriginalRotationWords.KeyEvenDirect M 8192 s (by decide) projected.latent trig.cos
  let s2 := (KeyOddCross.evaluate M 8192 s1).val
  have r1 : Trace (model M) caps (part 312 5) s1 s2 :=
    pin (KeyOddCross.trace M 8192 s1 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) KeyOddCross.source
  have w1 := OriginalRotationWords.KeyOddCross M 8192 s1 (by decide) (keep r0 (by decide +kernel) projected.latent) (keep r0 (by decide +kernel) trig.sin)
  let s3 := (KeySubtract.evaluate M 8192 s2).val
  have r2 : Trace (model M) caps (part 317 5) s2 s3 :=
    pin (KeySubtract.trace M 8192 s2 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) KeySubtract.source
  have w2 := OriginalRotationWords.KeySubtract M 8192 s2 (by decide) (keep r1 (by decide +kernel) w0) w1
  have before3 := r0.concat (r1.concat r2)
  let s4 := (KeyOddDirect.evaluate M 8192 s3).val
  have r3 : Trace (model M) caps (part 322 5) s3 s4 :=
    pin (KeyOddDirect.trace M 8192 s3 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) KeyOddDirect.source
  have w3 := OriginalRotationWords.KeyOddDirect M 8192 s3 (by decide) (keep before3 (by decide +kernel) projected.latent) (keep before3 (by decide +kernel) trig.cos)
  have before4 := before3.concat r3
  let s5 := (KeyEvenCross.evaluate M 8192 s4).val
  have r4 : Trace (model M) caps (part 327 5) s4 s5 :=
    pin (KeyEvenCross.trace M 8192 s4 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) KeyEvenCross.source
  have w4 := OriginalRotationWords.KeyEvenCross M 8192 s4 (by decide) (keep before4 (by decide +kernel) projected.latent) (keep before4 (by decide +kernel) trig.sin)
  let s6 := (KeyAdd.evaluate M 8192 s5).val
  have r5 : Trace (model M) caps (part 332 5) s5 s6 :=
    pin (KeyAdd.trace M 8192 s5 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) KeyAdd.source
  have w5 := OriginalRotationWords.KeyAdd M 8192 s5 (by decide) (keep r4 (by decide +kernel) w3) w4
  let s7 := (KeyPack.evaluate M 16384 s6).val
  have r6 : Trace (model M) caps (part 337 5) s6 s7 :=
    pin (KeyPack.trace M 16384 s6 caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) KeyPack.source
  have w6 := OriginalRotationWords.KeyPack M 16384 s6 (by decide) (keep (r3.concat (r4.concat r5)) (by decide +kernel) w2) w5
  exact ⟨_, pin (before4.concat (r4.concat (r5.concat r6))) (by rfl), w6⟩

attribute [local irreducible] OriginalConcatCode.Query.evaluate OriginalConcatCode.Key.evaluate in
private theorem numerical (rest : Algebra Word) (s : State Word) (projected : Projected s)
    (trig : OriginalTrigRun.Values s) :
    ∃ t, Trace (model (witnessRest rest)) caps (part 272 110) s t ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  let P := witnessRest rest
  obtain ⟨a, qr, qzero⟩ := query P s projected trig
  have next : Projected a :=
    ⟨keep qr (by decide +kernel) projected.mask, keep qr (by decide +kernel) projected.query,
     keep qr (by decide +kernel) projected.latent, keep qr (by decide +kernel) projected.keyValue,
     keep qr (by decide +kernel) projected.outputWeight⟩
  obtain ⟨b, kr, kzero⟩ := key P a next ⟨keep qr (by decide +kernel) trig.cos, keep qr (by decide +kernel) trig.sin⟩
  let c := (OriginalConcatCode.Query.evaluate P 393216 b).val
  let d := (OriginalConcatCode.Key.evaluate P 393216 c).val
  have packQ : Trace (model P) caps (part 342 5) b c := pin
    (OriginalConcatCode.Query.trace P 393216 b caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) OriginalConcatCode.Query.source
  have packK : Trace (model P) caps (part 347 5) c d := pin
    (OriginalConcatCode.Key.trace P 393216 c caps (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)) OriginalConcatCode.Key.source
  have q := OriginalConcatWords.query P 393216 b (by decide) (keep kr (by decide +kernel) next.query)
    (keep kr (by decide +kernel) qzero)
  have k := OriginalConcatWords.key P 393216 c (by decide) (keep (kr.concat packQ) (by decide +kernel) next.keyValue)
    (keep packQ (by decide +kernel) kzero)
  obtain ⟨e, dot, inf⟩ := OriginalDotReadback.execute P d (keep packK (by decide +kernel) q) k
  have attended := kr.concat (packQ.concat (packK.concat dot))
  obtain ⟨t, logits, nan⟩ := OriginalLogitRun.execute rest e inf (keep attended (by decide +kernel) next.mask)
  exact ⟨t, pin (qr.concat (attended.concat logits)) (by rfl), nan 0 (by decide)⟩

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (ReferenceProjected.backend rest) local_mla_fa4_te_rope_absorb_wgrad.WitnessInput.bounds (local_mla_fa4_te_rope_absorb_wgrad.Kernels.original.surfaceBody.take 382)
      (job.initial local_mla_fa4_te_rope_absorb_wgrad.WitnessInput.sample) t ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  let M := ReferenceProjected.backend rest
  obtain ⟨a, projected, data, trig⟩ := ReferenceProjected.execute rest job
  open ReferenceAngleSource in
    let cfg := AngleWords.profile (withKeyWidth (withSincos (local_mla_fa4_te_rope_nonabsorb_wgrad.Models.referenceSeed rest)))
    have inputs : Projected (relabel names.symm a) :=
      ⟨source_memory (names := names) (by decide +kernel) data.mask,
       source_memory (names := names) (by decide +kernel) data.query,
       source_memory (names := names) (by decide +kernel) data.latent,
       source_memory (names := names) (by decide +kernel) data.keyValue,
       source_memory (names := names) (by decide +kernel) data.outputWeight⟩
    have angle : OriginalTrigRun.Values (relabel names.symm a) :=
      ⟨source_memory (names := names) (by decide +kernel) trig.cos, source_memory (names := names) (by decide +kernel) trig.sin⟩
    obtain ⟨b, ran, word⟩ := numerical cfg (relabel names.symm a) inputs angle
    have layout : slice donorBody 272 70 ++ slice donorBody 342 40 = slice donorBody 272 110 := rfl
    have actual := transfer M _ _ a b (join Rotate.correspondence Score.correspondence)
      (FP.AbsorbCandidateBounds.append (Rotate.bounded M) (Score.bounded M)) (pin ran layout.symm)
    exact ⟨_, pin (projected.concat actual) (by rfl), (relabel_mem names b "vsoftmax" 0).trans word⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.ReferenceAttention
