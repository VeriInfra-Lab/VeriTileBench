import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradientTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.WriteAdjointRun

open VeriTile Triton FP.Structural
open local_mla_fa4_absorb_varlen_dx
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open FullCandidateRotation (finite_keep)
open AdjointModel (machine)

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

open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

private theorem keep_zero {A : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    {r : RegionName} {n : Nat} (ran : Trace A limits c s t)
    (safe : c.all (avoids r) = Bool.true) (before : ZeroMemory s r n) :
    ZeroMemory t r n := by
  intro i live
  obtain ⟨sign, obs⟩ := before i live
  exact ⟨sign, (preserved A r i c safe s t ran.ran).trans obs⟩

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
private theorem key (rest : Algebra Word) (s : State Word) (saved : FullCandidateStem.Saved s)
    (keyHead : MemoryAs s "candidate_vadd_18" 65536 (fun _ => bf plus16))
    (keyRotary : ZeroMemory s "candidate_vadd_23" 8192) :
    ∃ t, Trace (machine rest) limits (slice 1065 84) s t ∧
      MemoryAs t "candidate_vmm_11" 65536 (fun _ => bf plus16) := by
  obtain ⟨s1070, step1065, words1065⟩ := CandidateRms.Stage1065.execute rest s
    keyHead
  have run1070 := step1065
  obtain ⟨s1075, step1070, words1070⟩ := CandidateRms.Stage1070.execute rest s1070
    (words1065)
    (keep (run1070) (by decide +kernel) saved.keyGain)
  have run1075 := stitch 1065 5 5 run1070 step1070
  obtain ⟨s1080, step1075, words1075⟩ := CandidateRms.Stage1075.execute rest s1075
    (words1070)
    (keep (run1075) (by decide +kernel) saved.keyInput)
  have run1080 := stitch 1065 10 5 run1075 step1075
  obtain ⟨s1085, step1080, words1080⟩ := CandidateRms.Stage1080.execute rest s1080
    (keep (step1075) (by decide +kernel) words1070)
    (keep (run1080) (by decide +kernel) saved.keyNorm)
  have run1085 := stitch 1065 15 5 run1080 step1080
  obtain ⟨s1091, step1085, words1085⟩ := CandidateRms.Stage1085.execute rest s1085
    (keep (step1080) (by decide +kernel) words1075)
  have run1091 := stitch 1065 20 6 run1085 step1085
  obtain ⟨s1096, step1091, words1091⟩ := CandidateRms.Stage1091.execute rest s1091
    (keep (run1091) (by decide +kernel) saved.keyNorm)
  have run1096 := stitch 1065 26 5 run1091 step1091
  obtain ⟨s1101, step1096, words1096⟩ := CandidateRms.Stage1096.execute rest s1096
    (keep (step1091) (by decide +kernel) words1085)
  have run1101 := stitch 1065 31 5 run1096 step1096
  obtain ⟨s1106, step1101, words1101⟩ := CandidateRms.Stage1101.execute rest s1101
    (words1096)
    (keep (step1096) (by decide +kernel) words1091)
  have run1106 := stitch 1065 36 5 run1101 step1101
  obtain ⟨s1111, step1106, words1106⟩ := CandidateRms.Stage1106.execute rest s1106
    (words1101)
  have run1111 := stitch 1065 41 5 run1106 step1106
  obtain ⟨s1116, step1111, words1111⟩ := CandidateRms.Stage1111.execute rest s1111
    (keep (run1111) (by decide +kernel) saved.keyInput)
  have run1116 := stitch 1065 46 5 run1111 step1111
  obtain ⟨s1121, step1116, words1116⟩ := CandidateRms.Stage1116.execute rest s1116
    (words1111)
  have run1121 := stitch 1065 51 5 run1116 step1116
  obtain ⟨s1126, step1121, words1121⟩ := CandidateRms.Stage1121.execute rest s1121
    (keep (step1111.concat (step1116)) (by decide +kernel) words1106)
    (words1116)
  have run1126 := stitch 1065 56 5 run1121 step1121
  obtain ⟨s1131, step1126, words1126⟩ := CandidateRms.Stage1126.execute rest s1126
    (keep (step1085.concat (step1091.concat (step1096.concat (step1101.concat (step1106.concat (step1111.concat (step1116.concat (step1121)))))))) (by decide +kernel) words1080)
    (words1121)
  have run1131 := stitch 1065 61 5 run1126 step1126
  obtain ⟨s1136, step1131, words1131⟩ := CandidateRms.Stage1131.execute rest s1131
    (words1126)
  have run1136 := stitch 1065 66 5 run1131 step1131
  obtain ⟨s1141, step1136, words1136⟩ := RotaryAdjoint.Stage1136.execute rest s1136
    (signed_zero (words1131))
    (keep_zero run1136 (by decide +kernel) keyRotary)
  have run1141 := stitch 1065 71 5 run1136 step1136
  obtain ⟨s1149, step1141, words1141⟩ := AdjointMatrix.InputFromKey.execute rest s1141
    (words1136)
    (keep (run1141) (by decide +kernel) saved.keyWeight)
  have run1149 := stitch 1065 76 8 run1141 step1141
  exact ⟨s1149, run1149, words1141⟩

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
private theorem query (rest : Algebra Word) (s : State Word) (saved : FullCandidateStem.Saved s)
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

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (saved : FullCandidateStem.Saved s)
    (head : MemoryAs s "candidate_vadd_18" 65536 (fun _ => bf plus16))
    (keyRotary : ZeroMemory s "candidate_vadd_23" 8192) (queryRotary : ZeroMemory s "candidate_vcat_15" 196608) :
    ∃ t, Trace (machine rest) limits (slice 1065 180) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, inverseKey, keyGradient⟩ := key rest s saved head keyRotary
  have retained := FullCandidateStem.keep_saved inverseKey saved (by decide +kernel)
  obtain ⟨t, inverseQuery, zero⟩ := query rest a retained keyGradient
    (keep_zero inverseKey (by decide +kernel) queryRotary)
  exact ⟨t, stitch 1065 84 96 inverseKey inverseQuery, zero⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.WriteAdjointRun
