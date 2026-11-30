import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.RotaryAdjoint.KeyRotateA
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.RotaryAdjoint.KeyRotateB
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.RotaryAdjoint.QueryRotateA
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.RotaryAdjoint.QueryRotateB
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.RotaryAdjoint.KeyInterleave
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.RotaryAdjoint.QueryInterleave
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.RotaryAdjoint.KeyJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateRotationRun
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateEarlier

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateRotation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16)
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)

noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 22000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev slice (start len : Nat) := (body.drop start).take len

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s0 : State Word)
    (key : Zero16 s0 "candidate_vsum_1" 16384) (query : Zero16 s0 "candidate_vadd_10" 393216) :
    ∃ t, Trace (machine rest) caps (slice 557 105) s0 t ∧
      ZeroMemory t "candidate_vadd_16" 16384 ∧ ZeroMemory t "candidate_vcat_5" 393216 := by
  have key : ZeroMemory s0 "candidate_vsum_1" 16384 := fun i hi => ⟨Bool.false, key i hi⟩
  have query : ZeroMemory s0 "candidate_vadd_10" 393216 := fun i hi => ⟨Bool.false, query i hi⟩
  obtain ⟨s1, r0, v0⟩ := RotaryAdjoint.Stage557.execute rest s0
    key
  have to1 := r0
  obtain ⟨s2, r1, v1⟩ := RotaryAdjoint.Stage562.execute rest s1
    (zero_keep to1 (by decide +kernel) key)
  have to2 := next 557 5 5 to1 r1
  obtain ⟨s3, r2, v2⟩ := RotaryAdjoint.Stage567.execute rest s2
    (zero_keep to2 (by decide +kernel) key)
  have to3 := next 557 10 5 to2 r2
  obtain ⟨s4, r3, v3⟩ := RotaryAdjoint.Stage572.execute rest s3
    v2
  have to4 := next 557 15 5 to3 r3
  obtain ⟨s5, r4, v4⟩ := RotaryAdjoint.Stage577.execute rest s4
    (zero_keep ((r2.concat r3)) (by decide +kernel) v1)
    v3
  have to5 := next 557 20 5 to4 r4
  obtain ⟨s6, r5, v5⟩ := RotaryAdjoint.Stage582.execute rest s5
    (zero_keep to5 (by decide +kernel) key)
  have to6 := next 557 25 5 to5 r5
  obtain ⟨s7, r6, v6⟩ := RotaryAdjoint.Stage587.execute rest s6
    (zero_keep ((r1.concat (r2.concat (r3.concat (r4.concat r5))))) (by decide +kernel) v0)
    v5
  have to7 := next 557 30 5 to6 r6
  obtain ⟨s8, r7, v7⟩ := RotaryAdjoint.Stage592.execute rest s7
    (zero_keep to7 (by decide +kernel) query)
  have to8 := next 557 35 5 to7 r7
  obtain ⟨s9, r8, v8⟩ := RotaryAdjoint.Stage597.execute rest s8
    (zero_keep to8 (by decide +kernel) query)
  have to9 := next 557 40 5 to8 r8
  obtain ⟨s10, r9, v9⟩ := RotaryAdjoint.Stage602.execute rest s9
    (zero_keep to9 (by decide +kernel) query)
  have to10 := next 557 45 5 to9 r9
  obtain ⟨s11, r10, v10⟩ := RotaryAdjoint.Stage607.execute rest s10
    v9
  have to11 := next 557 50 5 to10 r10
  obtain ⟨s12, r11, v11⟩ := RotaryAdjoint.Stage612.execute rest s11
    (zero_keep ((r9.concat r10)) (by decide +kernel) v8)
    v10
  have to12 := next 557 55 5 to11 r11
  obtain ⟨s13, r12, v12⟩ := RotaryAdjoint.Stage617.execute rest s12
    (zero_keep to12 (by decide +kernel) query)
  have to13 := next 557 60 5 to12 r12
  obtain ⟨s14, r13, v13⟩ := RotaryAdjoint.Stage622.execute rest s13
    (zero_keep ((r8.concat (r9.concat (r10.concat (r11.concat r12))))) (by decide +kernel) v7)
    v12
  have to14 := next 557 65 5 to13 r13
  obtain ⟨s15, r14, v14⟩ := RotaryAdjoint.Stage627.execute rest s14
    (zero_keep ((r5.concat (r6.concat (r7.concat (r8.concat (r9.concat (r10.concat (r11.concat (r12.concat r13))))))))) (by decide +kernel) v4)
  have to15 := next 557 70 5 to14 r14
  obtain ⟨s16, r15, v15⟩ := RotaryAdjoint.Stage632.execute rest s15
    (zero_keep ((r7.concat (r8.concat (r9.concat (r10.concat (r11.concat (r12.concat (r13.concat r14)))))))) (by decide +kernel) v6)
  have to16 := next 557 75 5 to15 r15
  obtain ⟨s17, r16, v16⟩ := RotaryAdjoint.Stage637.execute rest s16
    (zero_keep r15 (by decide +kernel) v14)
    v15
  have to17 := next 557 80 5 to16 r16
  obtain ⟨s18, r17, v17⟩ := RotaryAdjoint.Stage642.execute rest s17
    (zero_keep ((r12.concat (r13.concat (r14.concat (r15.concat r16))))) (by decide +kernel) v11)
  have to18 := next 557 85 5 to17 r17
  obtain ⟨s19, r18, v18⟩ := RotaryAdjoint.Stage647.execute rest s18
    (zero_keep ((r14.concat (r15.concat (r16.concat r17)))) (by decide +kernel) v13)
  have to19 := next 557 90 5 to18 r18
  obtain ⟨s20, r19, v19⟩ := RotaryAdjoint.Stage652.execute rest s19
    (zero_keep r18 (by decide +kernel) v17)
    v18
  have to20 := next 557 95 5 to19 r19
  obtain ⟨s21, r20, v20⟩ := RotaryAdjoint.Stage657.execute rest s20
    (zero_keep to20 (by decide +kernel) query)
    v19
  have to21 := next 557 100 5 to20 r20
  exact ⟨s21, to21, zero_keep (r17.concat (r18.concat (r19.concat r20)))
    (by decide +kernel) v16, v20⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateRotation
