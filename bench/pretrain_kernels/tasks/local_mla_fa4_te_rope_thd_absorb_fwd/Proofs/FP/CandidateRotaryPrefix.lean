import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.AttentionPrefixFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotaryPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open CandidateRotationWords (ZeroMemory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open AttentionPrefixFrame (keep)
open TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody
private abbrev narrow (x : FP.Value .fp32) := FP.cast .bf16 .ieeeValue x

private theorem finite_angle (shifted : Bool) (i : Nat) :
    ∃ q, (CandidateAnglesRun.firstRow shifted i).toRat? = some q :=
  Option.isSome_iff_exists.mp
    (CandidatePosition.finite_angles shifted ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩)

private theorem partition (shifted : Bool) :
    ((body shifted).drop 186).take 30 ++
      (((body shifted).drop 216).take 20 ++
        (((body shifted).drop 236).take 25 ++
          (((body shifted).drop 261).take 5 ++
            (((body shifted).drop 266).take 20 ++ ((body shifted).drop 286).take 25)))) =
      ((body shifted).drop 186).take 125 := by
  cases shifted <;> rfl

private theorem keep_angles {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {angle : Fin 32 → FP.Value .fp32}
    (ran : Trace M limits code s t) (readonly : code.all (avoids "candidate_vmul_18") = Bool.true)
    (words : OriginLanes s "candidate_vmul_18" angle) :
    OriginLanes t "candidate_vmul_18" angle :=
  fun i => (preserved M "candidate_vmul_18" i.val code readonly s t ran.ran).trans (words i)

private theorem keep_query {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (readonly : code.all (avoids "candidate_vadd_5") = Bool.true)
    (words : ZeroMemory s "candidate_vadd_5" 512) : ZeroMemory t "candidate_vadd_5" 512 := by
  intro i inside
  obtain ⟨sign, word⟩ := words i inside
  exact ⟨sign, (preserved M "candidate_vadd_5" i code readonly s t ran.ran).trans word⟩

attribute [local irreducible] SourceLayout.candidateBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 1536 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vmm_2" 576 (fun i => bf (initialLatent (decide (i % 576 < 512))))) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 186 |>.take 125) s t ∧
      ZeroMemory t "candidate_vadd_5" 512 ∧ ZeroMemory t "candidate_vadd_6" 64 := by
  let angle := CandidateAnglesRun.firstRow shifted
  let cosine (i : Nat) := narrow (TrigonometricProfile.cosine (angle i))
  let sine (i : Nat) := narrow (TrigonometricProfile.sine (angle i))
  have cosFinite (i : Nat) (_ : i < 64) :
      ∃ sign magnitude, (cosine i).decode = .finite sign magnitude := by
    obtain ⟨q, realAngle⟩ := finite_angle shifted i
    exact TrigonometricProfile.cosine_finite realAngle
  have sinFinite (i : Nat) (_ : i < 64) :
      ∃ sign magnitude, (sine i).decode = .finite sign magnitude := by
    obtain ⟨q, realAngle⟩ := finite_angle shifted i
    exact TrigonometricProfile.sine_finite realAngle
  obtain ⟨a, qa, qAngle, kSeed⟩ := CandidateAnglesRun.query rest shifted s
  obtain ⟨b, qt, qCos, qSin⟩ := CandidateTrigonometry.execute rest Bool.false shifted a qAngle
  have qReady := keep (qa.concat qt) (by cases shifted <;> decide +kernel) query
  obtain ⟨c, qr, qZero⟩ := CandidateRotationRun.Query.execute rest shifted b qReady cosine sine
    qCos qSin cosFinite sinFinite
  have keyAngles := keep_angles (qt.concat qr) (by cases shifted <;> decide +kernel) kSeed
  obtain ⟨d, ka, kAngle⟩ := CandidateAnglesRun.key rest shifted c keyAngles
  obtain ⟨e, kt, kCos, kSin⟩ := CandidateTrigonometry.execute rest Bool.true shifted d kAngle
  have beforeKeyRotation := qa.concat (qt.concat (qr.concat (ka.concat kt)))
  have kReady := keep beforeKeyRotation (by cases shifted <;> decide +kernel) key
  obtain ⟨t, kr, kZero⟩ := CandidateRotationRun.Key.execute rest shifted e kReady cosine sine
    kCos kSin cosFinite sinFinite
  have qObserved := keep_query (ka.concat (kt.concat kr)) (by cases shifted <;> decide +kernel) qZero
  have ran : Trace (TrigonometricProfile.backend rest) limits
      (((body shifted).drop 186).take 30 ++ (((body shifted).drop 216).take 20 ++
        (((body shifted).drop 236).take 25 ++ (((body shifted).drop 261).take 5 ++
          (((body shifted).drop 266).take 20 ++ ((body shifted).drop 286).take 25))))) s t :=
    qa.concat (qt.concat (qr.concat (ka.concat (kt.concat kr))))
  exact ⟨t, pin ran (partition shifted), qObserved, kZero⟩

#axiomsClean finite_angle
#axiomsClean partition
#axiomsClean keep_angles
#axiomsClean keep_query
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotaryPrefix
