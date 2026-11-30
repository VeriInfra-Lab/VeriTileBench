import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAnglesRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateTrigonometry

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open TrigonometricStage (Stage ports word)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 21000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody

structure Plan where
  cosine : Stage
  sine : Stage
  cosineOutput : RegionName
  sineOutput : RegionName
  cosineCast : Nat
  sineCast : Nat
  offset : Nat

def plan (key : Bool) : Plan :=
  match key with
  | Bool.false => ⟨.queryCosine, .querySine, "candidate_vto_copy_24", "candidate_vto_copy_25", 42, 44, 216⟩
  | Bool.true => ⟨.keyCosine, .keySine, "candidate_vto_copy_26", "candidate_vto_copy_27", 52, 54, 266⟩

private theorem same_input (key : Bool) :
    (ports (plan key).cosine).input = (ports (plan key).sine).input := by
  cases key <;> rfl

private theorem cosine_source (key shifted : Bool) :
    ProgramCorrespondence (TrigonometricPrecision.names (plan key).cosineCast)
      (TrigonometricPrecision.code 8192 (ports (plan key).cosine).output (plan key).cosineOutput Bool.true).surfaceBody
      ((body shifted).drop ((plan key).offset + 5) |>.take 5) := by
  cases key
  · exact TrigonometricPrecision.candidate_query_cosine shifted
  · exact TrigonometricPrecision.candidate_key_cosine shifted

private theorem sine_source (key shifted : Bool) :
    ProgramCorrespondence (TrigonometricPrecision.names (plan key).sineCast)
      (TrigonometricPrecision.code 8192 (ports (plan key).sine).output (plan key).sineOutput Bool.true).surfaceBody
      ((body shifted).drop ((plan key).offset + 15) |>.take 5) := by
  cases key
  · exact TrigonometricPrecision.candidate_query_sine shifted
  · exact TrigonometricPrecision.candidate_key_sine shifted

private theorem partition (key shifted : Bool) :
    TrigonometricStage.sourceCode shifted (plan key).cosine ++
      (((body shifted).drop ((plan key).offset + 5)).take 5 ++
        (TrigonometricStage.sourceCode shifted (plan key).sine ++
          ((body shifted).drop ((plan key).offset + 15)).take 5)) =
      ((body shifted).drop (plan key).offset).take 20 := by
  cases key <;> cases shifted <;> rfl

private abbrev narrow (w : FP.Value .fp32) := FP.cast .bf16 .ieeeValue w

theorem execute (rest : Algebra Word) (key shifted : Bool) (s : State Word)
    (angles : MemoryAs s (ports (plan key).cosine).input 64 (fun i => fp (CandidateAnglesRun.firstRow shifted i))) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop (plan key).offset |>.take 20) s t ∧
      MemoryAs t (plan key).cosineOutput 64
        (fun i => bf (narrow (word (plan key).cosine (CandidateAnglesRun.firstRow shifted i)))) ∧
      MemoryAs t (plan key).sineOutput 64
        (fun i => bf (narrow (word (plan key).sine (CandidateAnglesRun.firstRow shifted i)))) := by
  let p := plan key
  let angle := CandidateAnglesRun.firstRow shifted
  have impossible : Bool.true = Bool.false → ∀ i < 64, (word p.cosine (angle i)).toRat?.isSome = Bool.true := by
    intro conflict
    cases conflict
  have impossibleSin : Bool.true = Bool.false → ∀ i < 64, (word p.sine (angle i)).toRat?.isSome = Bool.true := by
    intro conflict
    cases conflict
  obtain ⟨a, ca, cosine, caFrame⟩ := TrigonometricRun.trig rest shifted p.cosine s angle angles
    (by cases key <;> decide +kernel) (by cases key <;> decide +kernel)
  obtain ⟨b, cb, castCosine, cbFrame⟩ := TrigonometricRun.precision rest (ports p.cosine).output
    p.cosineOutput Bool.true a (fun i => word p.cosine (angle i)) cosine impossible
      (by cases key <;> decide +kernel) (by cases key <;> decide +kernel)
      ((body shifted).drop (p.offset + 5) |>.take 5) (TrigonometricPrecision.names p.cosineCast) rfl
      (cosine_source key shifted)
  have angleA := TrigonometricRun.preserve caFrame (r := (ports p.cosine).input)
    (by cases key <;> decide) angles
  have angleB : MemoryAs b (ports p.sine).input 64 (fun i => fp (angle i)) := by
    rw [← same_input key]
    exact TrigonometricRun.preserve cbFrame (by cases key <;> decide) angleA
  obtain ⟨c, sc, sine, scFrame⟩ := TrigonometricRun.trig rest shifted p.sine b angle angleB
    (by cases key <;> decide +kernel) (by cases key <;> decide +kernel)
  obtain ⟨t, st, castSine, stFrame⟩ := TrigonometricRun.precision rest (ports p.sine).output
    p.sineOutput Bool.true c (fun i => word p.sine (angle i)) sine impossibleSin
      (by cases key <;> decide +kernel) (by cases key <;> decide +kernel)
      ((body shifted).drop (p.offset + 15) |>.take 5) (TrigonometricPrecision.names p.sineCast) rfl
      (sine_source key shifted)
  have trace := ca.concat (cb.concat (sc.concat st))
  have complete : Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop p.offset |>.take 20) s t :=
    Eq.mp (congrArg (fun code => Trace (TrigonometricProfile.backend rest) limits code s t) (partition key shifted)) trace
  have cosineC := TrigonometricRun.preserve scFrame (r := p.cosineOutput)
    (by cases key <;> decide) castCosine
  exact ⟨t, complete, TrigonometricRun.preserve stFrame (by cases key <;> decide) cosineC, castSine⟩

#axiomsClean same_input
#axiomsClean cosine_source
#axiomsClean sine_source
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateTrigonometry
