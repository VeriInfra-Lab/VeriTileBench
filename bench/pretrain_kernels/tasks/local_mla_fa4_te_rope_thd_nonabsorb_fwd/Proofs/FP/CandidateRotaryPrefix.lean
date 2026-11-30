import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateKeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotaryPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateRotaryPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.AttentionPrefixFrame (keep)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000
attribute [local irreducible] Transfers

private abbrev limits := BufferBounds.bounds
private abbrev oldLimits := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev oldBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.candidateBody

private def ports : List RegionName :=
  ["candidate_vadd_5", "candidate_vcat_5", "candidate_vcat_6", "candidate_vcos_2", "candidate_vcos_3",
   "candidate_vdiv_2", "candidate_vmm_1", "candidate_vmul_17", "candidate_vmul_18",
   "candidate_vmul_19", "candidate_vmul_20", "candidate_vneg", "candidate_vpow_5",
   "candidate_vreciprocal_2", "candidate_vsin_2", "candidate_vsin_3", "candidate_vstack",
   "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27"]

private theorem capacity (r : RegionName) (present : r ∈ ports) : oldLimits r = limits r := by
  have checked : ports.all (fun p => decide (oldLimits p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem q_angles_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldLimits limits ((oldBody shifted).drop 186 |>.take 30) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem q_trig_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldLimits limits ((oldBody shifted).drop 216 |>.take 20) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem q_rotate_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldLimits limits ((oldBody shifted).drop 236 |>.take 25) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem k_angles_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldLimits limits ((oldBody shifted).drop 261 |>.take 5) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem k_trig_capacity {M : Algebra Word} (shifted : Bool) :
    Transfers M oldLimits limits ((oldBody shifted).drop 266 |>.take 20) := by
  cases shifted <;> prove_bound_transfer capacity

private theorem change_bounds {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (transfer : Transfers M oldLimits limits code) (ran : Trace M oldLimits code s t) :
    Trace M limits code s t :=
  ⟨ran.ran, VeriTile.Triton.FP.AbsorbCandidateBounds.trace M oldLimits limits code transfer s ran.safe⟩

private theorem finite_angle (shifted : Bool) (i : Nat) :
    ∃ q, (CandidateAnglesRun.firstRow shifted i).toRat? = some q :=
  Option.isSome_iff_exists.mp
    (CandidatePosition.finite_angles shifted ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩)

private theorem partition (shifted : Bool) :
    ((oldBody shifted).drop 186).take 30 ++
      (((oldBody shifted).drop 216).take 20 ++
        (((oldBody shifted).drop 236).take 25 ++
          (((oldBody shifted).drop 261).take 5 ++
            (((oldBody shifted).drop 266).take 20 ++ ((SourceLayout.candidateBody shifted).drop 286).take 25)))) =
      ((SourceLayout.candidateBody shifted).drop 186).take 125 := by
  cases shifted <;> rfl

attribute [local irreducible] SourceLayout.candidateBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 1536 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vmm_2" 320 (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits
      ((SourceLayout.candidateBody shifted).drop 186 |>.take 125) s t ∧
      ZeroMemory t "candidate_vadd_5" 512 ∧ ZeroMemory t "candidate_vadd_6" 64 := by
  let M := TrigonometricProfile.backend rest
  let angle := CandidateAnglesRun.firstRow shifted
  let cosine (i : Nat) := FP.cast .bf16 .ieeeValue (TrigonometricProfile.cosine (angle i))
  let sine (i : Nat) := FP.cast .bf16 .ieeeValue (TrigonometricProfile.sine (angle i))
  have cosFinite (i : Nat) (_ : i < 64) :
      ∃ sign magnitude, (cosine i).decode = .finite sign magnitude := by
    obtain ⟨q, h⟩ := finite_angle shifted i
    exact TrigonometricProfile.cosine_finite h
  have sinFinite (i : Nat) (_ : i < 64) :
      ∃ sign magnitude, (sine i).decode = .finite sign magnitude := by
    obtain ⟨q, h⟩ := finite_angle shifted i
    exact TrigonometricProfile.sine_finite h
  obtain ⟨a, rawA, qAngle, seed⟩ := CandidateAnglesRun.query rest shifted s
  obtain ⟨b, rawB, qCos, qSin⟩ := CandidateTrigonometry.execute rest Bool.false shifted a qAngle
  have qReady := keep (rawA.concat rawB) (by cases shifted <;> decide +kernel) query
  obtain ⟨c, rawC, qZero⟩ :=
    CandidateRotationRun.Query.execute rest shifted b qReady cosine sine qCos qSin cosFinite sinFinite
  have retained : OriginLanes c "candidate_vmul_18" (CandidatePosition.firstAngle shifted) := by
    intro i
    exact (preserved M "candidate_vmul_18" i.val _ (by cases shifted <;> decide +kernel)
      a c (rawB.concat rawC).ran).trans (seed i)
  obtain ⟨d, rawD, kAngle⟩ := CandidateAnglesRun.key rest shifted c retained
  obtain ⟨e, rawE, kCos, kSin⟩ := CandidateTrigonometry.execute rest Bool.true shifted d kAngle
  have kReady := keep (rawA.concat (rawB.concat (rawC.concat (rawD.concat rawE))))
    (by cases shifted <;> decide +kernel) key
  obtain ⟨t, rk, kZero⟩ :=
    CandidateKeyRotation.execute rest shifted e kReady cosine sine kCos kSin cosFinite sinFinite
  have qa := change_bounds (q_angles_capacity shifted) rawA
  have qt := change_bounds (q_trig_capacity shifted) rawB
  have qr := change_bounds (q_rotate_capacity shifted) rawC
  have ka := change_bounds (k_angles_capacity shifted) rawD
  have kt := change_bounds (k_trig_capacity shifted) rawE
  have finalKey := ka.concat (kt.concat rk)
  have ready : ZeroMemory t "candidate_vadd_5" 512 := by
    intro i h
    obtain ⟨sign, word⟩ := qZero i h
    exact ⟨sign, (preserved M "candidate_vadd_5" i _
      (by cases shifted <;> decide +kernel) c t finalKey.ran).trans word⟩
  exact ⟨t, pin (qa.concat (qt.concat (qr.concat finalKey))) (partition shifted), ready, kZero⟩

#axiomsClean capacity
#axiomsClean q_angles_capacity
#axiomsClean q_trig_capacity
#axiomsClean q_rotate_capacity
#axiomsClean k_angles_capacity
#axiomsClean k_trig_capacity
#axiomsClean change_bounds
#axiomsClean finite_angle
#axiomsClean partition
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateRotaryPrefix
