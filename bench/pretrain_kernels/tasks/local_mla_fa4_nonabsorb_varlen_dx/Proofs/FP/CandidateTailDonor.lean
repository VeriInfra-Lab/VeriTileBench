import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.RotaryAdjoint.HeadSum
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.RotaryAdjoint.HeadAdd
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.RotaryAdjoint.KeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.RotaryAdjoint.QueryRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.RotaryAdjoint.Scatter
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.RotaryAdjoint.PackKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.RotaryAdjoint.Writeback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointMatrix.QueryProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointMatrix.InputFromQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateRms.QueryProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateRms.QueryReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateRms.QueryCorrection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateRms.QueryNarrow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateTailDonor

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp sixteen32 inverse16 sixteen16 one16 queryWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine)

noncomputable section
set_option maxRecDepth 43000
set_option maxHeartbeats 29000000

private abbrev limits := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
private abbrev body := local_mla_fa4_absorb_varlen_dx.Kernels.candidate.surfaceBody
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private theorem stitch {A : Algebra Word} {s a t : State Word} (offset first last : Nat)
    (beginning : Trace A limits (slice offset first) s a)
    (ending : Trace A limits (slice (offset + first) last) a t) :
    Trace A limits (slice offset (first + last)) s t := by
  apply pin (beginning.concat ending)
  simp only [slice, ← List.drop_drop, ← List.take_add]

private theorem signed_zero {s : State Word} {r : RegionName} {n : Nat}
    (data : MemoryAs s r n (fun _ => bf plus16)) : ZeroMemory s r n :=
  fun i live => ⟨Bool.false, data i live⟩

open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

private theorem keep_zero {A : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    {r : RegionName} {n : Nat} (ran : Trace A limits c s t)
    (safe : c.all (avoids r) = Bool.true) (before : ZeroMemory s r n) :
    ZeroMemory t r n := by
  intro i live
  obtain ⟨sign, obs⟩ := before i live
  exact ⟨sign, (preserved A r i c safe s t ran.ran).trans obs⟩

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
theorem rotary (rest : Algebra Word) (s : State Word)
    (sum : ZeroMemory s "candidate_vsum_4" 8192)
    (querySeed : MemoryAs s "candidate_vcat_11" 196608 (fun _ => bf plus16))
    (sine : FiniteAngleCast.FiniteMemory s "candidate_vto_copy_15" 8192)
    (cosine : FiniteAngleCast.FiniteMemory s "candidate_vto_copy_14" 8192) :
    ∃ t, Trace (machine rest) limits (slice 960 105) s t ∧
      ZeroMemory t "candidate_vadd_23" 8192 ∧ ZeroMemory t "candidate_vcat_15" 196608 := by
  obtain ⟨s965, step960, words960⟩ := RotaryAdjoint.Stage960.execute rest s
    sum
    sine
  have run965 := step960
  obtain ⟨s970, step965, words965⟩ := RotaryAdjoint.Stage965.execute rest s965
    (keep_zero step960 (by decide +kernel) sum)
    (finite_keep (run965) (by decide +kernel) cosine)
  have run970 := stitch 960 5 5 run965 step965
  obtain ⟨s975, step970, words970⟩ := RotaryAdjoint.Stage970.execute rest s970
    (keep_zero (step960.concat step965) (by decide +kernel) sum)
  have run975 := stitch 960 10 5 run970 step970
  obtain ⟨s980, step975, words975⟩ := RotaryAdjoint.Stage975.execute rest s975
    (words970)
    (finite_keep (run975) (by decide +kernel) sine)
  have run980 := stitch 960 15 5 run975 step975
  obtain ⟨s985, step980, words980⟩ := RotaryAdjoint.Stage980.execute rest s980
    (keep_zero (step970.concat (step975)) (by decide +kernel) words965)
    (words975)
  have run985 := stitch 960 20 5 run980 step980
  obtain ⟨s990, step985, words985⟩ := RotaryAdjoint.Stage985.execute rest s985
    (keep_zero run985 (by decide +kernel) sum)
    (finite_keep (run985) (by decide +kernel) cosine)
  have run990 := stitch 960 25 5 run985 step985
  obtain ⟨s995, step990, words990⟩ := RotaryAdjoint.Stage990.execute rest s990
    (keep_zero (step965.concat (step970.concat (step975.concat (step980.concat (step985))))) (by decide +kernel) words960)
    (words985)
  have run995 := stitch 960 30 5 run990 step990
  obtain ⟨s1000, step995, words995⟩ := RotaryAdjoint.Stage995.execute rest s995
    (signed_zero (keep (run995) (by decide +kernel) querySeed))
    (finite_keep (run995) (by decide +kernel) sine)
  have run1000 := stitch 960 35 5 run995 step995
  obtain ⟨s1005, step1000, words1000⟩ := RotaryAdjoint.Stage1000.execute rest s1000
    (signed_zero (keep (run1000) (by decide +kernel) querySeed))
    (finite_keep (run1000) (by decide +kernel) cosine)
  have run1005 := stitch 960 40 5 run1000 step1000
  obtain ⟨s1010, step1005, words1005⟩ := RotaryAdjoint.Stage1005.execute rest s1005
    (signed_zero (keep (run1005) (by decide +kernel) querySeed))
  have run1010 := stitch 960 45 5 run1005 step1005
  obtain ⟨s1015, step1010, words1010⟩ := RotaryAdjoint.Stage1010.execute rest s1010
    (words1005)
    (finite_keep (run1010) (by decide +kernel) sine)
  have run1015 := stitch 960 50 5 run1010 step1010
  obtain ⟨s1020, step1015, words1015⟩ := RotaryAdjoint.Stage1015.execute rest s1015
    (keep_zero (step1005.concat (step1010)) (by decide +kernel) words1000)
    (words1010)
  have run1020 := stitch 960 55 5 run1015 step1015
  obtain ⟨s1025, step1020, words1020⟩ := RotaryAdjoint.Stage1020.execute rest s1020
    (signed_zero (keep (run1020) (by decide +kernel) querySeed))
    (finite_keep (run1020) (by decide +kernel) cosine)
  have run1025 := stitch 960 60 5 run1020 step1020
  obtain ⟨s1030, step1025, words1025⟩ := RotaryAdjoint.Stage1025.execute rest s1025
    (keep_zero (step1000.concat (step1005.concat (step1010.concat (step1015.concat (step1020))))) (by decide +kernel) words995)
    (words1020)
  have run1030 := stitch 960 65 5 run1025 step1025
  obtain ⟨s1035, step1030, words1030⟩ := RotaryAdjoint.Stage1030.execute rest s1030
    (keep_zero (step985.concat (step990.concat (step995.concat (step1000.concat (step1005.concat (step1010.concat (step1015.concat (step1020.concat (step1025))))))))) (by decide +kernel) words980)
  have run1035 := stitch 960 70 5 run1030 step1030
  obtain ⟨s1040, step1035, words1035⟩ := RotaryAdjoint.Stage1035.execute rest s1035
    (keep_zero (step995.concat (step1000.concat (step1005.concat (step1010.concat (step1015.concat (step1020.concat (step1025.concat (step1030)))))))) (by decide +kernel) words990)
  have run1040 := stitch 960 75 5 run1035 step1035
  obtain ⟨s1045, step1040, words1040⟩ := RotaryAdjoint.Stage1040.execute rest s1040
    (keep_zero (step1035) (by decide +kernel) words1030)
    (words1035)
  have run1045 := stitch 960 80 5 run1040 step1040
  obtain ⟨s1050, step1045, words1045⟩ := RotaryAdjoint.Stage1045.execute rest s1045
    (keep_zero (step1020.concat (step1025.concat (step1030.concat (step1035.concat (step1040))))) (by decide +kernel) words1015)
  have run1050 := stitch 960 85 5 run1045 step1045
  obtain ⟨s1055, step1050, words1050⟩ := RotaryAdjoint.Stage1050.execute rest s1050
    (keep_zero (step1030.concat (step1035.concat (step1040.concat (step1045)))) (by decide +kernel) words1025)
  have run1055 := stitch 960 90 5 run1050 step1050
  obtain ⟨s1060, step1055, words1055⟩ := RotaryAdjoint.Stage1055.execute rest s1055
    (keep_zero (step1050) (by decide +kernel) words1045)
    (words1050)
  have run1060 := stitch 960 95 5 run1055 step1055
  obtain ⟨s1065, step1060, words1060⟩ := RotaryAdjoint.Stage1060.execute rest s1060
    (signed_zero (keep run1060 (by decide +kernel) querySeed))
    (words1055)
  have run1065 := stitch 960 100 5 run1060 step1060
  exact ⟨s1065, run1065,
    keep_zero (step1045.concat (step1050.concat (step1055.concat step1060))) (by decide +kernel) words1040,
    words1060⟩

structure RmsInputs (s : State Word) : Prop where
  queryInput : MemoryAs s "candidate_vto_copy_18" 32768 (fun _ => fp sixteen32)
  queryNorm : MemoryAs s "candidate_vrsqrt" 128 (fun _ => fp inverse16)
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)

structure QueryInputs (s : State Word) : Prop extends RmsInputs s where
  queryWeight : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryHeads : MemoryAs s "candidate_vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
theorem rms (rest : Algebra Word) (s : State Word) (saved : RmsInputs s)
    (head : MemoryAs s "candidate_vmm_12" 32768 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice 1157 71) s t ∧
      MemoryAs t "candidate_vto_copy_73" 32768 (fun _ => bf plus16) := by
  obtain ⟨s1162, step1157, words1157⟩ := CandidateRms.Stage1157.execute rest s head
  have run1162 := step1157
  obtain ⟨s1167, step1162, words1162⟩ := CandidateRms.Stage1162.execute rest s1162
    (words1157)
    (keep (run1162) (by decide +kernel) saved.queryGain)
  have run1167 := stitch 1157 5 5 run1162 step1162
  obtain ⟨s1172, step1167, words1167⟩ := CandidateRms.Stage1167.execute rest s1167
    (words1162)
    (keep (run1167) (by decide +kernel) saved.queryInput)
  have run1172 := stitch 1157 10 5 run1167 step1167
  obtain ⟨s1177, step1172, words1172⟩ := CandidateRms.Stage1172.execute rest s1172
    (keep (step1167) (by decide +kernel) words1162)
    (keep (run1172) (by decide +kernel) saved.queryNorm)
  have run1177 := stitch 1157 15 5 run1172 step1172
  obtain ⟨s1183, step1177, words1177⟩ := CandidateRms.Stage1177.execute rest s1177
    (keep (step1172) (by decide +kernel) words1167)
  have run1183 := stitch 1157 20 6 run1177 step1177
  obtain ⟨s1188, step1183, words1183⟩ := CandidateRms.Stage1183.execute rest s1183
    (keep (run1183) (by decide +kernel) saved.queryNorm)
  have run1188 := stitch 1157 26 5 run1183 step1183
  obtain ⟨s1193, step1188, words1188⟩ := CandidateRms.Stage1188.execute rest s1188
    (keep (step1183) (by decide +kernel) words1177)
  have run1193 := stitch 1157 31 5 run1188 step1188
  obtain ⟨s1198, step1193, words1193⟩ := CandidateRms.Stage1193.execute rest s1193
    (words1188)
    (keep (step1188) (by decide +kernel) words1183)
  have run1198 := stitch 1157 36 5 run1193 step1193
  obtain ⟨s1203, step1198, words1198⟩ := CandidateRms.Stage1198.execute rest s1198
    (words1193)
  have run1203 := stitch 1157 41 5 run1198 step1198
  obtain ⟨s1208, step1203, words1203⟩ := CandidateRms.Stage1203.execute rest s1203
    (keep (run1203) (by decide +kernel) saved.queryInput)
  have run1208 := stitch 1157 46 5 run1203 step1203
  obtain ⟨s1213, step1208, words1208⟩ := CandidateRms.Stage1208.execute rest s1208
    (words1203)
  have run1213 := stitch 1157 51 5 run1208 step1208
  obtain ⟨s1218, step1213, words1213⟩ := CandidateRms.Stage1213.execute rest s1213
    (keep (step1203.concat (step1208)) (by decide +kernel) words1198)
    (words1208)
  have run1218 := stitch 1157 56 5 run1213 step1213
  obtain ⟨s1223, step1218, words1218⟩ := CandidateRms.Stage1218.execute rest s1218
    (keep (step1177.concat (step1183.concat (step1188.concat (step1193.concat (step1198.concat (step1203.concat (step1208.concat (step1213)))))))) (by decide +kernel) words1172)
    (words1213)
  have run1223 := stitch 1157 61 5 run1218 step1218
  obtain ⟨s1228, step1223, words1223⟩ := CandidateRms.Stage1223.execute rest s1223
    (words1218)
  have run1228 := stitch 1157 66 5 run1223 step1223
  exact ⟨s1228, run1228, words1223⟩

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
theorem query (rest : Algebra Word) (s : State Word) (saved : QueryInputs s)
    (keyGradient : MemoryAs s "candidate_vmm_11" 65536 (fun _ => bf plus16))
    (queryRotary : ZeroMemory s "candidate_vcat_15" 196608) :
    ∃ t, Trace (machine rest) limits (slice 1149 96) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨s1157, step1149, words1149⟩ := AdjointMatrix.QueryProjection.execute rest s
    queryRotary
    saved.queryHeads
  have run1157 := step1149
  obtain ⟨s1162, step1157, words1157⟩ := CandidateRms.Stage1157.execute rest s1157
    (words1149)
  have run1162 := stitch 1149 8 5 run1157 step1157
  obtain ⟨s1167, step1162, words1162⟩ := CandidateRms.Stage1162.execute rest s1162
    (words1157)
    (keep (run1162) (by decide +kernel) saved.queryGain)
  have run1167 := stitch 1149 13 5 run1162 step1162
  obtain ⟨s1172, step1167, words1167⟩ := CandidateRms.Stage1167.execute rest s1167
    (words1162)
    (keep (run1167) (by decide +kernel) saved.queryInput)
  have run1172 := stitch 1149 18 5 run1167 step1167
  obtain ⟨s1177, step1172, words1172⟩ := CandidateRms.Stage1172.execute rest s1172
    (keep (step1167) (by decide +kernel) words1162)
    (keep (run1172) (by decide +kernel) saved.queryNorm)
  have run1177 := stitch 1149 23 5 run1172 step1172
  obtain ⟨s1183, step1177, words1177⟩ := CandidateRms.Stage1177.execute rest s1177
    (keep (step1172) (by decide +kernel) words1167)
  have run1183 := stitch 1149 28 6 run1177 step1177
  obtain ⟨s1188, step1183, words1183⟩ := CandidateRms.Stage1183.execute rest s1183
    (keep (run1183) (by decide +kernel) saved.queryNorm)
  have run1188 := stitch 1149 34 5 run1183 step1183
  obtain ⟨s1193, step1188, words1188⟩ := CandidateRms.Stage1188.execute rest s1188
    (keep (step1183) (by decide +kernel) words1177)
  have run1193 := stitch 1149 39 5 run1188 step1188
  obtain ⟨s1198, step1193, words1193⟩ := CandidateRms.Stage1193.execute rest s1193
    (words1188)
    (keep (step1188) (by decide +kernel) words1183)
  have run1198 := stitch 1149 44 5 run1193 step1193
  obtain ⟨s1203, step1198, words1198⟩ := CandidateRms.Stage1198.execute rest s1198
    (words1193)
  have run1203 := stitch 1149 49 5 run1198 step1198
  obtain ⟨s1208, step1203, words1203⟩ := CandidateRms.Stage1203.execute rest s1203
    (keep (run1203) (by decide +kernel) saved.queryInput)
  have run1208 := stitch 1149 54 5 run1203 step1203
  obtain ⟨s1213, step1208, words1208⟩ := CandidateRms.Stage1208.execute rest s1208
    (words1203)
  have run1213 := stitch 1149 59 5 run1208 step1208
  obtain ⟨s1218, step1213, words1213⟩ := CandidateRms.Stage1213.execute rest s1213
    (keep (step1203.concat (step1208)) (by decide +kernel) words1198)
    (words1208)
  have run1218 := stitch 1149 64 5 run1213 step1213
  obtain ⟨s1223, step1218, words1218⟩ := CandidateRms.Stage1218.execute rest s1218
    (keep (step1177.concat (step1183.concat (step1188.concat (step1193.concat (step1198.concat (step1203.concat (step1208.concat (step1213)))))))) (by decide +kernel) words1172)
    (words1213)
  have run1223 := stitch 1149 69 5 run1218 step1218
  obtain ⟨s1228, step1223, words1223⟩ := CandidateRms.Stage1223.execute rest s1223
    (words1218)
  have run1228 := stitch 1149 74 5 run1223 step1223
  obtain ⟨s1236, step1228, words1228⟩ := AdjointMatrix.InputFromQuery.execute rest s1228
    (signed_zero (words1223))
    (keep (run1228) (by decide +kernel) saved.queryWeight)
  have run1236 := stitch 1149 79 8 run1228 step1228
  obtain ⟨s1241, step1236, words1236⟩ := RotaryAdjoint.Stage1236.execute rest s1236
    (keep run1236 (by decide +kernel) keyGradient)
    (words1228)
  have run1241 := stitch 1149 87 5 run1236 step1236
  obtain ⟨s1245, step1241, words1241⟩ := RotaryAdjoint.Stage1241.execute rest s1241
    (words1236)
  have done := stitch 1149 92 4 run1241 step1241
  exact ⟨s1245, done, words1241 0 (by decide)⟩


#axiomsClean rotary
#axiomsClean rms
#axiomsClean query

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateTailDonor
