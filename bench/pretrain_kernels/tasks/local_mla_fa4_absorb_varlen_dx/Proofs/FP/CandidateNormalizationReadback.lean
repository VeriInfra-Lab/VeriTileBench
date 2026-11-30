import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateProjectedRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateNormalizationReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model sixteen16 sixteen32 inverse16 initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 19500000

private abbrev limits := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev code := SourceLayout.candidateBody Bool.false
private abbrev slice (start length : Nat) := (code.drop start).take length

private theorem query_source :
    (QueryNormWiden.code 32768).surfaceBody ++
      (QueryNormSquare.code 32768).surfaceBody ++
      (QueryNormMean.code 128).surfaceBody ++
      (QueryNormEpsilon.code 128).surfaceBody ++
      (QueryNormInverseRoot.code 128).surfaceBody = slice 88 26 := rfl

attribute [local irreducible]
  QueryNormWiden.evaluate QueryNormSquare.evaluate QueryNormMean.evaluate
  QueryNormEpsilon.evaluate QueryNormInverseRoot.evaluate in
theorem query (M : Algebra Word) (s : State Word)
    (seed : MemoryAs s "candidate_vmm" 32768 (fun _ => bf sixteen16)) :
    ∃ t, Trace (model M) limits (slice 88 26) s t ∧
      MemoryAs t "candidate_vto_copy_20" 32768 (fun _ => fp sixteen32) ∧
      MemoryAs t "candidate_vrsqrt" 128 (fun _ => fp inverse16) := by
  let p0 := QueryNormWiden.evaluate M 32768 s
  have run0 : Trace (model M) limits (QueryNormWiden.code 32768).surfaceBody s p0.val :=
    ⟨p0.property, QueryNormWiden.safe M 32768 s limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  let s0 := p0.val
  have widened := QueryNormWiden.readback M 32768 s (by decide) seed
  let p1 := QueryNormSquare.evaluate M 32768 s0
  let s1 := p1.val
  have run1 : Trace (model M) limits (QueryNormSquare.code 32768).surfaceBody s0 s1 :=
    ⟨p1.property, QueryNormSquare.safe M 32768 s0 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w1 := QueryNormSquare.readback M 32768 s0 (by decide) widened
  let p2 := QueryNormMean.evaluate M 128 s1
  let s2 := p2.val
  have run2 : Trace (model M) limits (QueryNormMean.code 128).surfaceBody s1 s2 :=
    ⟨p2.property, QueryNormMean.safe M 128 s1 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w2 := QueryNormMean.readback M 128 s1 (by decide) w1
  let p3 := QueryNormEpsilon.evaluate M 128 s2
  let s3 := p3.val
  have run3 : Trace (model M) limits (QueryNormEpsilon.code 128).surfaceBody s2 s3 :=
    ⟨p3.property, QueryNormEpsilon.safe M 128 s2 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w3 := QueryNormEpsilon.readback M 128 s2 (by decide) w2
  let p4 := QueryNormInverseRoot.evaluate M 128 s3
  let s4 := p4.val
  have run4 : Trace (model M) limits (QueryNormInverseRoot.code 128).surfaceBody s3 s4 :=
    ⟨p4.property, QueryNormInverseRoot.safe M 128 s3 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w4 := QueryNormInverseRoot.readback M 128 s3 (by decide) w3
  have tail := run1.concat (run2.concat (run3.concat run4))
  exact ⟨s4, pin (run0.concat tail) query_source,
    keep tail (by decide +kernel) widened, w4⟩

#axiomsClean query_source
#axiomsClean query

private theorem key_source :
    (KeyNormWiden.code 65536).surfaceBody ++
      (KeyNormSquare.code 65536).surfaceBody ++
      (KeyNormMean.code 128).surfaceBody ++
      (KeyNormEpsilon.code 128).surfaceBody ++
      (KeyNormInverseRoot.code 128).surfaceBody = slice 145 26 := rfl

attribute [local irreducible]
  KeyNormWiden.evaluate KeyNormSquare.evaluate KeyNormMean.evaluate
  KeyNormEpsilon.evaluate KeyNormInverseRoot.evaluate in
theorem key (M : Algebra Word) (s : State Word)
    (divisor : (model M).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (seed : MemoryAs s "candidate_vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (model M) limits (slice 145 26) s t ∧
      MemoryAs t "candidate_vto_copy_22" 65536 (fun _ => fp sixteen32) ∧
      MemoryAs t "candidate_vrsqrt_1" 128 (fun _ => fp inverse16) := by
  let p0 := KeyNormWiden.evaluate M 65536 s
  let s0 := p0.val
  have run0 : Trace (model M) limits (KeyNormWiden.code 65536).surfaceBody s s0 :=
    ⟨p0.property, KeyNormWiden.safe M 65536 s limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have widened := KeyNormWiden.readback M 65536 s (by decide) seed
  let p1 := KeyNormSquare.evaluate M 65536 s0
  let s1 := p1.val
  have run1 : Trace (model M) limits (KeyNormSquare.code 65536).surfaceBody s0 s1 :=
    ⟨p1.property, KeyNormSquare.safe M 65536 s0 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w1 := KeyNormSquare.readback M 65536 s0 (by decide) widened
  let p2 := KeyNormMean.evaluate M 128 s1
  let s2 := p2.val
  have run2 : Trace (model M) limits (KeyNormMean.code 128).surfaceBody s1 s2 :=
    ⟨p2.property, KeyNormMean.safe M 128 s1 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w2 := KeyNormMean.readback M 128 s1 (by decide) divisor w1
  let p3 := KeyNormEpsilon.evaluate M 128 s2
  let s3 := p3.val
  have run3 : Trace (model M) limits (KeyNormEpsilon.code 128).surfaceBody s2 s3 :=
    ⟨p3.property, KeyNormEpsilon.safe M 128 s2 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w3 := KeyNormEpsilon.readback M 128 s2 (by decide) w2
  let p4 := KeyNormInverseRoot.evaluate M 128 s3
  let s4 := p4.val
  have run4 : Trace (model M) limits (KeyNormInverseRoot.code 128).surfaceBody s3 s4 :=
    ⟨p4.property, KeyNormInverseRoot.safe M 128 s3 limits (by decide +kernel) (by decide) (by decide +kernel)⟩
  have w4 := KeyNormInverseRoot.readback M 128 s3 (by decide) w3
  have tail := run1.concat (run2.concat (run3.concat run4))
  exact ⟨s4, pin (run0.concat tail) key_source,
    keep tail (by decide +kernel) widened, w4⟩

#axiomsClean key_source
#axiomsClean key


private theorem split_source (start first count : Nat) :
    slice start first ++ slice (start + first) count = slice start (first + count) := by
  simp only [slice, ← List.drop_drop, ← List.take_add]

private theorem tail_of {A : Algebra Word} {before after : List ComputeStmt}
    {s a t : State Word} (first : Trace A limits before s a)
    (all : Trace A limits (before ++ after) s t) : Trace A limits after a t := by
  have ran := all.ran
  rw [run_append, first.ran, Option.bind_some] at ran
  exact ⟨ran, ((Safety.traceSafeList_append A limits before after s).mp all.safe).2 a first.ran⟩

private theorem cut {A : Algebra Word} {before after : List ComputeStmt} {s t : State Word}
    (all : Trace A limits (before ++ after) s t) :
    ∃ a, Trace A limits before s a ∧ Trace A limits after a t := by
  have ran := all.ran
  rw [run_append] at ran
  cases found : run A before s with
  | none => simp [found] at ran
  | some a =>
    have safe := (Safety.traceSafeList_append A limits before after s).mp all.safe
    have first : Trace A limits before s a := ⟨found, safe.1⟩
    exact ⟨a, first, tail_of first all⟩

structure Readback (s : State Word) : Prop where
  queryInput : MemoryAs s "candidate_vto_copy_20" 32768 (fun _ => fp sixteen32)
  queryNorm : MemoryAs s "candidate_vrsqrt" 128 (fun _ => fp inverse16)
  keyInput : MemoryAs s "candidate_vto_copy_22" 65536 (fun _ => fp sixteen32)
  keyNorm : MemoryAs s "candidate_vrsqrt_1" 128 (fun _ => fp inverse16)

open local_mla_fa4_absorb_fwd.ProjectionPrelude (Prepared)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (preserved)

attribute [local irreducible] SourceLayout.candidateBody in
theorem execute (M : Algebra Word) (s t : State Word)
    (divisor : (model M).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (prepared : Prepared "candidate_" s)
    (ran : Trace (model M) limits (ProjectionCorrespondence.candidate Bool.false) s t)
    (latent : MemoryAs t "candidate_vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    Readback t := by
  have tokens : MemoryAs s "input0" 65536 (fun i =>
      bf (VeriTile.Triton.FP.NonAbsorbWideScore.tokens i)) :=
    fun i hi => prepared.tokens i (by omega)
  have weights : MemoryAs s "candidate_vto_copy" 131072
      (fun i => bf (initialLatent (decide (i % 512 = 0)))) := by
    intro i hi
    have word := prepared.queryWeight i hi
    by_cases active : i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using word
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using word
  obtain ⟨a, first, _, seed⟩ := CandidateQuerySeed.execute M Bool.false limits s tokens weights
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have afterSeed : Trace (model M) limits (slice 88 98) a t :=
    tail_of first ((split_source 80 8 98).symm ▸ ran)
  obtain ⟨b, q, qInput, qNorm⟩ := query M a seed
  have afterQuery : Trace (model M) limits (slice 114 72) b t :=
    tail_of q ((split_source 88 26 72).symm ▸ afterSeed)
  have throughLatent : Trace (model M) limits (slice 114 31 ++ slice 145 41) b t :=
    (split_source 114 31 41).symm ▸ afterQuery
  obtain ⟨k, _, afterLatent⟩ := cut throughLatent
  have back : MemoryAs k "candidate_vmm_2" 73728
      (fun i => bf (initialLatent (decide (i % 576 < 512)))) :=
    fun i hi => (preserved (model M) "candidate_vmm_2" i _ (by decide +kernel)
      k t afterLatent.ran).symm.trans (latent i hi)
  obtain ⟨c, v, kInput, kNorm⟩ := key M k divisor back
  have afterKey : Trace (model M) limits (slice 171 15) c t :=
    tail_of v ((split_source 145 26 15).symm ▸ afterLatent)
  exact ⟨keep afterQuery (by decide +kernel) qInput, keep afterQuery (by decide +kernel) qNorm,
    keep afterKey (by decide +kernel) kInput, keep afterKey (by decide +kernel) kNorm⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateNormalizationReadback
