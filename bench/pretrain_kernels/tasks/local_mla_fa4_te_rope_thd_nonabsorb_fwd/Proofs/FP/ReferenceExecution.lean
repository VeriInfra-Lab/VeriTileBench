import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceGuard
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.QueryRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.KeyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceKeyHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceKeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceObservedTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model headLane nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open ProjectionRun (Prepared Inputs)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 23000000

private abbrev bounds := BufferBounds.bounds
private abbrev body := SourceLayout.referenceBody

private theorem keep {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M bounds code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i h => (preserved M r i code readonly s t ran.ran).trans (data i h)

private theorem extend {M : Algebra Word} {s t u : State Word} {code : List ComputeStmt}
    (offset span : Nat) (before : Trace M bounds (code.take offset) s t)
    (after : Trace M bounds ((code.drop offset).take span) t u) :
    Trace M bounds (code.take (offset + span)) s u :=
  pin (before.concat after) (List.take_add (l := code) (i := offset) (j := span)).symm

private theorem angle_finite (shifted : Bool) (i : Nat) :
    ∃ q, (ReferenceAnglesRun.firstRow shifted i).toRat? = some q :=
  Option.isSome_iff_exists.mp
    (CandidatePosition.finite_angles shifted ⟨i % 32, Nat.mod_lt _ (by decide)⟩)

private theorem after_guard {M : Algebra Word} {s t : State Word} (shifted : Bool)
    (run : Trace M bounds ((body shifted).drop 80 |>.take 115) s t)
    (data : Prepared "" s) : Prepared "" t where
  input := keep run (by cases shifted <;> decide +kernel) data.input
  queryProjection := keep run (by cases shifted <;> decide +kernel) data.queryProjection
  queryGain := keep run (by cases shifted <;> decide +kernel) data.queryGain
  queryHeads := keep run (by cases shifted <;> decide +kernel) data.queryHeads
  keyProjection := keep run (by cases shifted <;> decide +kernel) data.keyProjection
  keyGain := keep run (by cases shifted <;> decide +kernel) data.keyGain
  keyHeads := keep run (by cases shifted <;> decide +kernel) data.keyHeads
  outputWeight := keep run (by cases shifted <;> decide +kernel) data.outputWeight

private theorem after_query {M : Algebra Word} {s t : State Word} (shifted : Bool)
    (run : Trace M bounds ((body shifted).drop 195 |>.take 57) s t)
    (data : Prepared "" s) : Prepared "" t where
  input := keep run (by cases shifted <;> decide +kernel) data.input
  queryProjection := keep run (by cases shifted <;> decide +kernel) data.queryProjection
  queryGain := keep run (by cases shifted <;> decide +kernel) data.queryGain
  queryHeads := keep run (by cases shifted <;> decide +kernel) data.queryHeads
  keyProjection := keep run (by cases shifted <;> decide +kernel) data.keyProjection
  keyGain := keep run (by cases shifted <;> decide +kernel) data.keyGain
  keyHeads := keep run (by cases shifted <;> decide +kernel) data.keyHeads
  outputWeight := keep run (by cases shifted <;> decide +kernel) data.outputWeight

attribute [local irreducible] SourceLayout.referenceBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (TrigonometricProfile.backend rest) bounds (body shifted) s t ∧
      t.mem "out" 0 = bf nan16 := by
  let M := TrigonometricProfile.primitive rest
  let base := AngleWords.profile (TrigonometricProfile.withSincos rest)
  obtain ⟨a, projection, words⟩ := ProjectionRun.reference base shifted s input
  obtain ⟨b, guard, prepared⟩ := ReferenceGuard.execute rest shifted a
  let data := after_guard shifted guard words
  obtain ⟨c, query, qWords⟩ := QueryRun.reference M shifted b data
  let keyData := after_query shifted query data
  obtain ⟨d, key, latent, kWords⟩ := KeyRun.reference M shifted c keyData
  obtain ⟨e, heads, _, keyHeads⟩ := ReferenceKeyHeads.execute M shifted bounds d kWords
    (keep key (by cases shifted <;> decide +kernel) keyData.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cosFinite (i : Nat) (_ : i < 32) :
      ∃ sign magnitude, (ReferenceGuard.cosine shifted i).decode = .finite sign magnitude := by
    obtain ⟨q, h⟩ := angle_finite shifted i
    exact TrigonometricProfile.cosine_finite h
  have sinFinite (i : Nat) (_ : i < 32) :
      ∃ sign magnitude, (ReferenceGuard.sine shifted i).decode = .finite sign magnitude := by
    obtain ⟨q, h⟩ := angle_finite shifted i
    exact TrigonometricProfile.sine_finite h
  have prefixHeads := query.concat (key.concat heads)
  have qAtE : MemoryAs e "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))) :=
    keep (key.concat heads) (by cases shifted <;> decide +kernel) (fun i h => qWords i (by omega))
  have cosine := keep prefixHeads (by cases shifted <;> decide +kernel) prepared.cosine
  have sine := keep prefixHeads (by cases shifted <;> decide +kernel) prepared.sine
  obtain ⟨f, rotateQ, qZero⟩ := ReferenceObservedTail.query_rotation rest shifted e qAtE
    (ReferenceGuard.cosine shifted) (ReferenceGuard.sine shifted) cosine sine cosFinite sinFinite
  obtain ⟨g, rotateK, kZero, _⟩ := ReferenceKeyRotation.execute rest shifted f
    (keep (heads.concat rotateQ) (by cases shifted <;> decide +kernel)
      (fun i h => latent i (by omega)))
    (ReferenceGuard.cosine shifted) (ReferenceGuard.sine shifted)
    (keep rotateQ (by cases shifted <;> decide +kernel) cosine)
    (keep rotateQ (by cases shifted <;> decide +kernel) sine) cosFinite sinFinite
  have qReady : ZeroMemory g "vcat_5" 64 := by
    intro i h
    obtain ⟨sign, word⟩ := qZero i h
    have readonly : (((body shifted).drop 344).take 35).all (avoids "vcat_5") = Bool.true := by
      cases shifted <;> decide +kernel
    exact ⟨sign, (preserved (TrigonometricProfile.backend rest) "vcat_5" i _ readonly f g rotateK.ran).trans word⟩
  have rotated := rotateQ.concat rotateK
  have beforeTail := prefixHeads.concat rotated
  obtain ⟨t, tail, out⟩ := ReferenceObservedTail.execute rest shifted g
    (keep rotated (by cases shifted <;> decide +kernel) qAtE)
    (keep rotated (by cases shifted <;> decide +kernel) keyHeads) qReady kZero
    (keep beforeTail (by cases shifted <;> decide +kernel) prepared.mask)
    (keep (guard.concat beforeTail) (by cases shifted <;> decide +kernel) words.outputWeight)
  have at195 := extend 80 115 projection guard
  have at252 := extend 195 57 at195 query
  have at301 := extend 252 49 at252 key
  have at309 := extend 301 8 at301 heads
  have at344 := extend 309 35 at309 rotateQ
  have at379 := extend 344 35 at344 rotateK
  have wholeTrace := extend 379 61 at379 tail
  have whole : (body shifted).take 440 = body shifted := by
    rw [← SourceLayout.reference_length shifted, List.take_length]
  exact ⟨t, pin wholeTrace whole, out⟩

#axiomsClean keep
#axiomsClean extend
#axiomsClean angle_finite
#axiomsClean after_guard
#axiomsClean after_query
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceExecution
