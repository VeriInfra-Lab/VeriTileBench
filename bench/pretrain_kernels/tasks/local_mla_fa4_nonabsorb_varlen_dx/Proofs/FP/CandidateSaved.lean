import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateInitialSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateQuerySeedSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateQueryNormSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateKeyWidenSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateKeyNormSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateNormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateNormalizationReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateSaved

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp tokens sixteen16 sixteen32 inverse16 initialLatent one16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 23000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev chunk (atIndex count : Nat) := (body.drop atIndex).take count

structure Data (s : State Word) : Prop where
  qInput : MemoryAs s "candidate_vto_copy_18" 32768 (fun _ => fp sixteen32)
  qNorm : MemoryAs s "candidate_vrsqrt" 128 (fun _ => fp inverse16)
  kInput : MemoryAs s "candidate_vto_copy_20" 32768 (fun _ => fp sixteen32)
  kNorm : MemoryAs s "candidate_vrsqrt_1" 128 (fun _ => fp inverse16)
  qGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  kGain : MemoryAs s "candidate_vto_copy_4" 256 (fun _ => bf one16)
  qWeight : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  qHeads : MemoryAs s "candidate_vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  kWeight : MemoryAs s "candidate_vto_copy_3" 163840
    (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))

theorem carry {M : Algebra Word} {limit : RegionName → Nat} {s t : State Word} {work : List ComputeStmt}
    (ran : Trace M limit work s t)
    (frame : (["candidate_vto_copy_18", "candidate_vrsqrt", "candidate_vto_copy_20", "candidate_vrsqrt_1",
      "candidate_vto_copy_1", "candidate_vto_copy_4", "candidate_vto_copy", "candidate_vto_copy_2",
      "candidate_vto_copy_3"] : List RegionName).all (fun r => work.all (avoids r)) = Bool.true)
    (data : Data s) : Data t := by
  have preserve {r : RegionName} {n : Nat} {words : Nat → Cell Word}
      (live : r ∈ (["candidate_vto_copy_18", "candidate_vrsqrt", "candidate_vto_copy_20", "candidate_vrsqrt_1",
        "candidate_vto_copy_1", "candidate_vto_copy_4", "candidate_vto_copy", "candidate_vto_copy_2",
        "candidate_vto_copy_3"] : List RegionName)) (field : MemoryAs s r n words) :
      MemoryAs t r n words :=
    keep ran (List.all_eq_true.mp frame r live) field
  exact ⟨preserve (by decide) data.qInput, preserve (by decide) data.qNorm,
    preserve (by decide) data.kInput, preserve (by decide) data.kNorm, preserve (by decide) data.qGain,
    preserve (by decide) data.kGain, preserve (by decide) data.qWeight,
    preserve (by decide) data.qHeads, preserve (by decide) data.kWeight⟩

private theorem after {M : Algebra Word} {before later : List ComputeStmt} {s a t : State Word}
    (pre : Trace M caps before s a) (all : Trace M caps (before ++ later) s t) :
    Trace M caps later a t := by
  have run := all.ran
  rw [run_append, pre.ran, Option.bind_some] at run
  exact ⟨run, ((Safety.traceSafeList_append M caps before later s).mp all.safe).2 a pre.ran⟩

private theorem split_layout (i n m : Nat) : chunk i n ++ chunk (i + n) m = chunk i (n + m) := by
  simp only [chunk, ← List.drop_drop, ← List.take_add]

private theorem all_after_prep : body.take 80 ++ chunk 80 170 = body.take 250 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem cast_inputs (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) caps (body.take 80) s t ∧ Prepared "candidate_" t := by
  let p := CandidateInitialSource.names
  let q := local_mla_fa4_nonabsorb_varlen_fwd.CandidateSource.names
  let base := local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile (withSincos rest)
  have pull {r : RegionName} {len : Nat} {word : Nat → Cell Word}
      (hp : p.regions r = r) (hq : q.regions r = r) (data : MemoryAs s r len word) :
      MemoryAs (relabel q.symm (relabel p.symm s)) r len word :=
    source_memory hq (source_memory hp data)
  have read : Inputs (relabel q.symm (relabel p.symm s)) :=
    ⟨pull (by decide +kernel) (by decide +kernel) input.input,
      pull (by decide +kernel) (by decide +kernel) input.queryProjection,
      pull (by decide +kernel) (by decide +kernel) input.queryGain,
      pull (by decide +kernel) (by decide +kernel) input.queryHeads,
      pull (by decide +kernel) (by decide +kernel) input.keyProjection,
      pull (by decide +kernel) (by decide +kernel) input.keyGain,
      pull (by decide +kernel) (by decide +kernel) input.keyHeads,
      pull (by decide +kernel) (by decide +kernel) input.outputWeight⟩
  obtain ⟨t, old, casted⟩ :=
    local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun.candidate base Bool.false _ read
  have donor := local_mla_fa4_nonabsorb_varlen_fwd.CandidateSource.Projection.transport (backend rest)
    (relabel p.symm s) t old
  have checked := CandidateInitialSource.execute (backend rest) s (relabel q t) donor
  have push {r : RegionName} {len : Nat} {word : Nat → Cell Word}
      (hp : p.regions r = r) (hq : q.regions r = r) (data : MemoryAs t r len word) :
      MemoryAs (relabel p (relabel q t)) r len word :=
    target_memory hp (target_memory hq data)
  exact ⟨relabel p (relabel q t), checked,
    ⟨push (by decide +kernel) (by decide +kernel) casted.input,
      push (by decide +kernel) (by decide +kernel) casted.queryProjection,
      push (by decide +kernel) (by decide +kernel) casted.queryGain,
      push (by decide +kernel) (by decide +kernel) casted.queryHeads,
      push (by decide +kernel) (by decide +kernel) casted.keyProjection,
      push (by decide +kernel) (by decide +kernel) casted.keyGain,
      push (by decide +kernel) (by decide +kernel) casted.keyHeads,
      push (by decide +kernel) (by decide +kernel) casted.outputWeight⟩⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem after_geometry (rest : Algebra Word) (s t : State Word) (weights : Prepared "candidate_" s)
    (matrix : Trace (backend rest) caps (chunk 144 106) s t)
    (latent : MemoryAs t "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    Data t := by
  let M := backend rest
  let m := primitive rest
  let p := CandidateQuerySeedSource.names
  have token : MemoryAs s "input0" 65536 (fun i => bf (tokens i)) :=
    fun i live => weights.input i (by omega)
  have projection : MemoryAs s "candidate_vto_copy" 131072
      (fun i => bf (initialLatent (decide (i % 512 = 0)))) := by
    intro i live
    have word := weights.queryProjection i live
    by_cases active : i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using word
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using word
  obtain ⟨c, query, _, seed⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.CandidateQuerySeed.execute
    m Bool.false CandidateQuerySeedSource.former (relabel p.symm s)
    (source_memory (names := p) (by decide +kernel) token)
    (source_memory (names := p) (by decide +kernel) projection)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let c' := relabel p c
  have qRun := CandidateQuerySeedSource.Slice.execute M s c query
  have left := after qRun (pin matrix (split_layout 144 8 98).symm)
  let n := CandidateQueryNormSource.names
  have data := target_memory (names := p) (by decide +kernel : p.regions "candidate_vmm" = "candidate_vmm") seed
  obtain ⟨d, normal, qInput, qNorm⟩ := local_mla_fa4_absorb_varlen_dx.CandidateNormalizationReadback.query
    m (relabel n.symm c') (source_memory (names := n) (by decide +kernel) data)
  let d' := relabel n d
  have normalRun := CandidateQueryNormSource.Slice.execute M c' d normal
  have left := after normalRun (pin left (split_layout 152 26 72).symm)
  obtain ⟨e, _, keyTail⟩ := split (pin left (split_layout 178 31 41).symm)
  have observed : MemoryAs e "candidate_vmm_2" 40960
      (fun i => bf (initialLatent (decide (i % 320 < 256)))) :=
    fun i live => (preserved M "candidate_vmm_2" i _ (by decide +kernel) e t keyTail.ran).symm.trans
      (latent i live)
  let k := CandidateKeyWidenSource.names
  let e' := relabel k.symm e
  let widen := local_mla_fa4_te_rope_thd_nonabsorb_fwd.KeyNormWiden.evaluate m 32768 e'
  have wideWord := local_mla_fa4_te_rope_thd_nonabsorb_fwd.KeyNormWiden.readback m 32768 e' (by decide)
    (source_memory (names := k) (by decide +kernel) observed)
  have widened : Trace M CandidateKeyWidenSource.former
      (CandidateKeyWidenSource.slice CandidateKeyWidenSource.donor 145 5) e' widen.val :=
    pin ⟨widen.property, local_mla_fa4_te_rope_thd_nonabsorb_fwd.KeyNormWiden.safe m 32768 e'
      CandidateKeyWidenSource.former (by decide +kernel) (by decide) (by decide +kernel)⟩
      (local_mla_fa4_te_rope_thd_nonabsorb_fwd.KeyNormWiden.source Bool.false)
  let f := relabel k widen.val
  have wideRun := CandidateKeyWidenSource.Slice.execute M e widen.val widened
  have remaining := after wideRun (pin keyTail (split_layout 209 5 36).symm)
  let h := CandidateKeyNormSource.names
  have available : MemoryAs f "candidate_vto_copy_20" 32768 (fun _ => fp sixteen32) :=
    target_memory (names := k) (by decide +kernel) wideWord
  obtain ⟨g, keyNorm, kWord⟩ := CandidateNormalizationWords.inverse_root m (relabel h.symm f)
    (source_memory (names := h) (by decide +kernel) available)
  have keyNormRun := CandidateKeyNormSource.Slice.execute M f g keyNorm
  have remainder := after keyNormRun (pin remaining (split_layout 214 21 15).symm)
  exact ⟨keep left (by decide +kernel) (target_memory (names := n) (by decide +kernel) qInput),
    keep left (by decide +kernel) (target_memory (names := n) (by decide +kernel) qNorm),
    keep (keyNormRun.concat remainder) (by decide +kernel) available,
    keep remainder (by decide +kernel) (target_memory (names := h) (by decide +kernel) kWord),
    keep matrix (by decide +kernel) weights.queryGain, keep matrix (by decide +kernel) weights.keyGain,
    keep matrix (by decide +kernel) weights.queryProjection, keep matrix (by decide +kernel) weights.queryHeads,
    keep matrix (by decide +kernel) weights.keyProjection⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem readback (rest : Algebra Word) (s t : State Word) (input : Inputs s)
    (recorded : Trace (backend rest) caps (body.take 250) s t) (fields : CandidateForward.Projected t) :
    Data t := by
  obtain ⟨a, first, weights⟩ := cast_inputs rest s input
  have remainder := after first (pin recorded all_after_prep.symm)
  obtain ⟨b, angles, matrix⟩ := split (pin remainder (split_layout 80 64 106).symm)
  have ready : Prepared "candidate_" b :=
    ⟨keep angles (by decide +kernel) weights.input,
      keep angles (by decide +kernel) weights.queryProjection,
      keep angles (by decide +kernel) weights.queryGain,
      keep angles (by decide +kernel) weights.queryHeads,
      keep angles (by decide +kernel) weights.keyProjection,
      keep angles (by decide +kernel) weights.keyGain,
      keep angles (by decide +kernel) weights.keyHeads,
      keep angles (by decide +kernel) weights.outputWeight⟩
  exact after_geometry rest b t ready matrix fields.key

#axiomsClean cast_inputs
#axiomsClean after_geometry
#axiomsClean carry
#axiomsClean readback

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateSaved
