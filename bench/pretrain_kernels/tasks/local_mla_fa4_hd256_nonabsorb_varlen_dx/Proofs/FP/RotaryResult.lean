import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.RotaryAdjoint.KeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.RotaryAdjoint.QueryRotation.Products
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.RotaryAdjoint.QueryRotation.Combine
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.RotaryAdjoint.Scatter.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.RotaryAdjoint.Scatter.Query
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.RotaryResult

open local_mla_fa4_absorb_varlen_dx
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

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.candidate.surfaceBody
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

attribute [local irreducible] Kernels.candidate in
theorem rotary (rest : Algebra Word) (s : State Word)
    (sum : ZeroMemory s "candidate_vsum_1" 8192)
    (querySeed : MemoryAs s "candidate_vadd_14" 262144 (fun _ => bf plus16))
    (sine : FiniteAngleCast.FiniteMemory s "candidate_vto_copy_15" 8192)
    (cosine : FiniteAngleCast.FiniteMemory s "candidate_vto_copy_14" 8192) :
    ∃ t, Trace (machine rest) limits (slice 754 105) s t ∧
      ZeroMemory t "candidate_vadd_20" 8192 ∧ ZeroMemory t "candidate_vcat_9" 262144 := by
  obtain ⟨s965, step960, words960⟩ := RotaryAdjoint.Stage754.execute rest s
    sum
    sine
  have run965 := step960
  obtain ⟨s970, step965, words965⟩ := RotaryAdjoint.Stage759.execute rest s965
    (keep_zero step960 (by decide +kernel) sum)
    (finite_keep (run965) (by decide +kernel) cosine)
  have run970 := stitch 754 5 5 run965 step965
  obtain ⟨s975, step970, words970⟩ := RotaryAdjoint.Stage764.execute rest s970
    (keep_zero (step960.concat step965) (by decide +kernel) sum)
  have run975 := stitch 754 10 5 run970 step970
  obtain ⟨s980, step975, words975⟩ := RotaryAdjoint.Stage769.execute rest s975
    (words970)
    (finite_keep (run975) (by decide +kernel) sine)
  have run980 := stitch 754 15 5 run975 step975
  obtain ⟨s985, step980, words980⟩ := RotaryAdjoint.Stage774.execute rest s980
    (keep_zero (step970.concat (step975)) (by decide +kernel) words965)
    (words975)
  have run985 := stitch 754 20 5 run980 step980
  obtain ⟨s990, step985, words985⟩ := RotaryAdjoint.Stage779.execute rest s985
    (keep_zero run985 (by decide +kernel) sum)
    (finite_keep (run985) (by decide +kernel) cosine)
  have run990 := stitch 754 25 5 run985 step985
  obtain ⟨s995, step990, words990⟩ := RotaryAdjoint.Stage784.execute rest s990
    (keep_zero (step965.concat (step970.concat (step975.concat (step980.concat (step985))))) (by decide +kernel) words960)
    (words985)
  have run995 := stitch 754 30 5 run990 step990
  obtain ⟨s1000, step995, words995⟩ := RotaryAdjoint.Stage789.execute rest s995
    (signed_zero (keep (run995) (by decide +kernel) querySeed))
    (finite_keep (run995) (by decide +kernel) sine)
  have run1000 := stitch 754 35 5 run995 step995
  obtain ⟨s1005, step1000, words1000⟩ := RotaryAdjoint.Stage794.execute rest s1000
    (signed_zero (keep (run1000) (by decide +kernel) querySeed))
    (finite_keep (run1000) (by decide +kernel) cosine)
  have run1005 := stitch 754 40 5 run1000 step1000
  obtain ⟨s1010, step1005, words1005⟩ := RotaryAdjoint.Stage799.execute rest s1005
    (signed_zero (keep (run1005) (by decide +kernel) querySeed))
  have run1010 := stitch 754 45 5 run1005 step1005
  obtain ⟨s1015, step1010, words1010⟩ := RotaryAdjoint.Stage804.execute rest s1010
    (words1005)
    (finite_keep (run1010) (by decide +kernel) sine)
  have run1015 := stitch 754 50 5 run1010 step1010
  obtain ⟨s1020, step1015, words1015⟩ := RotaryAdjoint.Stage809.execute rest s1015
    (keep_zero (step1005.concat (step1010)) (by decide +kernel) words1000)
    (words1010)
  have run1020 := stitch 754 55 5 run1015 step1015
  obtain ⟨s1025, step1020, words1020⟩ := RotaryAdjoint.Stage814.execute rest s1020
    (signed_zero (keep (run1020) (by decide +kernel) querySeed))
    (finite_keep (run1020) (by decide +kernel) cosine)
  have run1025 := stitch 754 60 5 run1020 step1020
  obtain ⟨s1030, step1025, words1025⟩ := RotaryAdjoint.Stage819.execute rest s1025
    (keep_zero (step1000.concat (step1005.concat (step1010.concat (step1015.concat (step1020))))) (by decide +kernel) words995)
    (words1020)
  have run1030 := stitch 754 65 5 run1025 step1025
  obtain ⟨s1035, step1030, words1030⟩ := RotaryAdjoint.Stage824.execute rest s1030
    (keep_zero (step985.concat (step990.concat (step995.concat (step1000.concat (step1005.concat (step1010.concat (step1015.concat (step1020.concat (step1025))))))))) (by decide +kernel) words980)
  have run1035 := stitch 754 70 5 run1030 step1030
  obtain ⟨s1040, step1035, words1035⟩ := RotaryAdjoint.Stage829.execute rest s1035
    (keep_zero (step995.concat (step1000.concat (step1005.concat (step1010.concat (step1015.concat (step1020.concat (step1025.concat (step1030)))))))) (by decide +kernel) words990)
  have run1040 := stitch 754 75 5 run1035 step1035
  obtain ⟨s1045, step1040, words1040⟩ := RotaryAdjoint.Stage834.execute rest s1040
    (keep_zero (step1035) (by decide +kernel) words1030)
    (words1035)
  have run1045 := stitch 754 80 5 run1040 step1040
  obtain ⟨s1050, step1045, words1045⟩ := RotaryAdjoint.Stage839.execute rest s1045
    (keep_zero (step1020.concat (step1025.concat (step1030.concat (step1035.concat (step1040))))) (by decide +kernel) words1015)
  have run1050 := stitch 754 85 5 run1045 step1045
  obtain ⟨s1055, step1050, words1050⟩ := RotaryAdjoint.Stage844.execute rest s1050
    (keep_zero (step1030.concat (step1035.concat (step1040.concat (step1045)))) (by decide +kernel) words1025)
  have run1055 := stitch 754 90 5 run1050 step1050
  obtain ⟨s1060, step1055, words1055⟩ := RotaryAdjoint.Stage849.execute rest s1055
    (keep_zero (step1050) (by decide +kernel) words1045)
    (words1050)
  have run1060 := stitch 754 95 5 run1055 step1055
  obtain ⟨s1065, step1060, words1060⟩ := RotaryAdjoint.Stage854.execute rest s1060
    (signed_zero (keep run1060 (by decide +kernel) querySeed))
    (words1055)
  have run1065 := stitch 754 100 5 run1060 step1060
  exact ⟨s1065, run1065,
    keep_zero (step1045.concat (step1050.concat (step1055.concat step1060))) (by decide +kernel) words1040,
    words1060⟩

#axiomsClean rotary
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.RotaryResult
