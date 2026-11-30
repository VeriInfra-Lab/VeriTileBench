import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.FullAnglesRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.FullTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.FullRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.AttentionPrefixFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor

open VeriTile Triton FP.Structural
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_wgrad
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

private abbrev limits := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody
private abbrev narrow (x : FP.Value .fp32) := FP.cast .bf16 .ieeeValue x

private theorem finite_angle (shifted : Bool) (i : Nat) :
    ∃ q, (FullTrigWords.table shifted (FullTrigWords.index i)).toRat? = some q :=
  Option.isSome_iff_exists.mp
    (FullTrigWords.finite shifted _ _)

private theorem partition (shifted : Bool) :
    ((body shifted).drop 186).take 30 ++
      (((body shifted).drop 216).take 20 ++
        (((body shifted).drop 236).take 25 ++
          (((body shifted).drop 261).take 5 ++ ((body shifted).drop 266).take 20))) =
      ((body shifted).drop 186).take 100 := by
  cases shifted <;> rfl

abbrev cosine (shifted : Bool) (i : Nat) := narrow (TrigonometricProfile.cosine
  (FullTrigWords.table shifted (FullTrigWords.index i)))

abbrev sine (shifted : Bool) (i : Nat) := narrow (TrigonometricProfile.sine
  (FullTrigWords.table shifted (FullTrigWords.index i)))

theorem cosine_finite (shifted : Bool) (i : Nat) :
    ∃ sign magnitude, (cosine shifted i).decode = .finite sign magnitude := by
  obtain ⟨q, h⟩ := finite_angle shifted i
  exact TrigonometricProfile.cosine_finite h

theorem sine_finite (shifted : Bool) (i : Nat) :
    ∃ sign magnitude, (sine shifted i).decode = .finite sign magnitude := by
  obtain ⟨q, h⟩ := finite_angle shifted i
  exact TrigonometricProfile.sine_finite h

structure Data (shifted : Bool) (s : State Word) : Prop where
  qzeros : ZeroMemory s "candidate_vadd_5" 65536
  queryCos : MemoryAs s "candidate_vto_copy_24" 8192 (fun i => bf (cosine shifted i))
  querySin : MemoryAs s "candidate_vto_copy_25" 8192 (fun i => bf (sine shifted i))
  cosines : MemoryAs s "candidate_vto_copy_26" 8192 (fun i => bf (cosine shifted i))
  sines : MemoryAs s "candidate_vto_copy_27" 8192 (fun i => bf (sine shifted i))

attribute [local irreducible] SourceLayout.candidateBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body shifted).drop 186 |>.take 100) s t ∧ Data shifted t := by
  obtain ⟨a, qa, qAngle, kSeed⟩ := FullAnglesRun.query rest shifted s
  obtain ⟨b, qt, qCos, qSin⟩ := FullTrigonometry.execute rest Bool.false shifted a qAngle
  have qReady := keep (qa.concat qt) (by cases shifted <;> decide +kernel) query
  obtain ⟨c, qr, qZero⟩ := FullRotationRun.Query.execute rest shifted b qReady (cosine shifted) (sine shifted)
    qCos qSin (fun i _ => cosine_finite shifted i) (fun i _ => sine_finite shifted i)
  have keyAngles := keep (qt.concat qr) (by cases shifted <;> decide +kernel) kSeed
  obtain ⟨d, ka, kAngle⟩ := FullAnglesRun.key rest shifted c keyAngles
  obtain ⟨e, kt, kCos, kSin⟩ := FullTrigonometry.execute rest Bool.true shifted d kAngle
  have qObserved : ZeroMemory e "candidate_vadd_5" 65536 := by
    intro i hi
    obtain ⟨sign, word⟩ := qZero i hi
    exact ⟨sign, (preserved (TrigonometricProfile.backend rest) "candidate_vadd_5" i _
      (by cases shifted <;> decide +kernel) _ _ (ka.concat kt).ran).trans word⟩
  have afterQuery := qr.concat (ka.concat kt)
  have qc := keep afterQuery (by cases shifted <;> decide +kernel) qCos
  have qs := keep afterQuery (by cases shifted <;> decide +kernel) qSin
  exact ⟨e, pin (qa.concat (qt.concat (qr.concat (ka.concat kt)))) (partition shifted), ⟨qObserved,qc,qs,kCos,kSin⟩⟩

#axiomsClean finite_angle
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTrigDonor
