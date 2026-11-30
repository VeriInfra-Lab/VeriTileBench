import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateGradientJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateHeadGradientWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateDense.HeadRotaryBegin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateDense.HeadGradientAdd
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateDense.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateDense.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateDense.Slices
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.BackendAgreement

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFrontSource (targetBody limits slice)
open Arithmetic (withBf16Add withBf16Negate)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 11000000

private abbrev machine (rest : Algebra Word) := backend (withBf16Add (withBf16Negate rest))

theorem stitch {M : Algebra Word} {s a t : State Word} (start front last : Nat)
    (first : Trace M limits (slice targetBody start front) s a)
    (tail : Trace M limits (slice targetBody (start + front) last) a t) :
    Trace M limits (slice targetBody start (front + last)) s t := by
  have source : slice targetBody start front ++ slice targetBody (start + front) last =
      slice targetBody start (front + last) := by
    simpa only [slice, List.drop_drop, Nat.add_comm start front] using
      (List.take_add (l := targetBody.drop start) (i := front) (j := last)).symm
  exact pin (first.concat tail) source

theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {v : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n v) : MemoryAs t r n v :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (data i hi)

attribute [local irreducible] Kernels.candidate in
private theorem heads (rest : Algebra Word) (s : State Word)
    (key : MemoryAs s "candidate_vcat_8" 524288 (fun _ => bf plus16))
    (value : MemoryAs s "candidate_vcat_9" 524288 (fun _ => bf plus16))
    (heads : CandidateHeadGradientWords.Coefficients s) :
    ∃ t, Trace (machine rest) limits (slice targetBody 687 19) s t ∧
      MemoryAs t "candidate_vsum_3" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vadd_14" 131072 (fun _ => bf plus16) := by
  obtain ⟨s693, run687, w687⟩ := CandidateDense.Stage687.execute_zero rest s
    key
  obtain ⟨s697, run693, w693⟩ := CandidateHeadGradientWords.execute (withBf16Add (withBf16Negate rest)) .key s693
    (keep run687 (by decide +kernel) key) (keep run687 (by decide +kernel) heads)
  have through697 := stitch 687 6 4 run687 run693
  obtain ⟨s701, run697, w697⟩ := CandidateHeadGradientWords.execute (withBf16Add (withBf16Negate rest)) .value s697
    (keep through697 (by decide +kernel) value) (keep through697 (by decide +kernel) heads)
  have through701 := stitch 687 10 4 through697 run697
  obtain ⟨s706, run701, w701⟩ := CandidateDense.Stage701.execute_zero rest s701
    (keep run697 (by decide +kernel) w693) w697
  have through706 := stitch 687 14 5 through701 run701
  let configured := withBf16Add (withBf16Negate rest)
  have numerical : Trace (local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.backend configured)
      limits (slice targetBody 687 19) s s706 := through706
  have aligned : Trace (machine rest) limits (slice targetBody 687 19) s s706 :=
    Eq.mpr (congrArg (fun m => Trace m limits (slice targetBody 687 19) s s706)
      (BackendAgreement.candidate_models configured)) numerical
  exact ⟨s706, aligned, (keep (run693.concat (run697.concat run701)) (by decide +kernel) w687), w701⟩

attribute [local irreducible] Kernels.candidate in
private theorem keyRotary (rest : Algebra Word) (s : State Word)
    (grad : MemoryAs s "candidate_vsum_3" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice targetBody 706 35) s t ∧
      MemoryAs t "candidate_vadd_15" 8192 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vadd_16" 8192 (fun _ => bf plus16) := by
  obtain ⟨s711, run706, w706⟩ := CandidateDense.Stage706.execute_zero rest s
    grad
  obtain ⟨s716, run711, w711⟩ := CandidateDense.Stage711.execute_zero rest s711
    (keep run706 (by decide +kernel) grad)
  have through716 := stitch 706 5 5 run706 run711
  obtain ⟨s721, run716, w716⟩ := CandidateDense.Stage716.execute_zero rest s716
    (keep through716 (by decide +kernel) grad)
  have through721 := stitch 706 10 5 through716 run716
  obtain ⟨s726, run721, w721⟩ := CandidateDense.Stage721.execute_zero rest s721
    w716
  have through726 := stitch 706 15 5 through721 run721
  obtain ⟨s731, run726, w726⟩ := CandidateDense.Stage726.execute_zero rest s726
    (keep (run716.concat run721) (by decide +kernel) w711) w721
  have through731 := stitch 706 20 5 through726 run726
  obtain ⟨s736, run731, w731⟩ := CandidateDense.Stage731.execute_zero rest s731
    (keep through731 (by decide +kernel) grad)
  have through736 := stitch 706 25 5 through731 run731
  obtain ⟨s741, run736, w736⟩ := CandidateDense.Stage736.execute_zero rest s736
    (keep (run711.concat (run716.concat (run721.concat (run726.concat run731)))) (by decide +kernel) w706) w731
  have through741 := stitch 706 30 5 through736 run736
  exact ⟨s741, through741, (keep (run731.concat run736) (by decide +kernel) w726), w736⟩

attribute [local irreducible] Kernels.candidate in
private theorem queryRotary (rest : Algebra Word) (s : State Word)
    (grad : MemoryAs s "candidate_vcat_7" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice targetBody 741 35) s t ∧
      MemoryAs t "candidate_vadd_17" 65536 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vadd_18" 65536 (fun _ => bf plus16) := by
  obtain ⟨s746, run741, w741⟩ := CandidateDense.Stage741.execute_zero rest s
    grad
  obtain ⟨s751, run746, w746⟩ := CandidateDense.Stage746.execute_zero rest s746
    (keep run741 (by decide +kernel) grad)
  have through751 := stitch 741 5 5 run741 run746
  obtain ⟨s756, run751, w751⟩ := CandidateDense.Stage751.execute_zero rest s751
    (keep through751 (by decide +kernel) grad)
  have through756 := stitch 741 10 5 through751 run751
  obtain ⟨s761, run756, w756⟩ := CandidateDense.Stage756.execute_zero rest s756
    w751
  have through761 := stitch 741 15 5 through756 run756
  obtain ⟨s766, run761, w761⟩ := CandidateDense.Stage761.execute_zero rest s761
    (keep (run751.concat run756) (by decide +kernel) w746) w756
  have through766 := stitch 741 20 5 through761 run761
  obtain ⟨s771, run766, w766⟩ := CandidateDense.Stage766.execute_zero rest s766
    (keep through766 (by decide +kernel) grad)
  have through771 := stitch 741 25 5 through766 run766
  obtain ⟨s776, run771, w771⟩ := CandidateDense.Stage771.execute_zero rest s771
    (keep (run746.concat (run751.concat (run756.concat (run761.concat run766)))) (by decide +kernel) w741) w766
  have through776 := stitch 741 30 5 through771 run771
  exact ⟨s776, through776, (keep (run766.concat run771) (by decide +kernel) w761), w771⟩

attribute [local irreducible] Kernels.candidate in
private theorem slices (rest : Algebra Word) (s : State Word)
    (keyOdd : MemoryAs s "candidate_vadd_15" 8192 (fun _ => bf plus16))
    (keyEven : MemoryAs s "candidate_vadd_16" 8192 (fun _ => bf plus16))
    (queryOdd : MemoryAs s "candidate_vadd_17" 65536 (fun _ => bf plus16))
    (queryEven : MemoryAs s "candidate_vadd_18" 65536 (fun _ => bf plus16))
    (query : MemoryAs s "candidate_vcat_7" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice targetBody 776 35) s t ∧
      MemoryAs t "candidate_vadd_19" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_11" 524288 (fun _ => bf plus16) := by
  obtain ⟨s781, run776, w776⟩ := CandidateDense.Stage776.execute_zero rest s
    keyOdd
  obtain ⟨s786, run781, w781⟩ := CandidateDense.Stage781.execute_zero rest s781
    (keep run776 (by decide +kernel) keyEven)
  have through786 := stitch 776 5 5 run776 run781
  obtain ⟨s791, run786, w786⟩ := CandidateDense.Stage786.execute_zero rest s786
    (keep run781 (by decide +kernel) w776) w781
  have through791 := stitch 776 10 5 through786 run786
  obtain ⟨s796, run791, w791⟩ := CandidateDense.Stage791.execute_zero rest s791
    (keep through791 (by decide +kernel) queryOdd)
  have through796 := stitch 776 15 5 through791 run791
  obtain ⟨s801, run796, w796⟩ := CandidateDense.Stage796.execute_zero rest s796
    (keep through796 (by decide +kernel) queryEven)
  have through801 := stitch 776 20 5 through796 run796
  obtain ⟨s806, run801, w801⟩ := CandidateDense.Stage801.execute_zero rest s801
    (keep run796 (by decide +kernel) w791) w796
  have through806 := stitch 776 25 5 through801 run801
  obtain ⟨s811, run806, w806⟩ := CandidateDense.Stage806.execute_zero rest s806
    (keep through806 (by decide +kernel) query) w801
  have through811 := stitch 776 30 5 through806 run806
  exact ⟨s811, through811, (keep (run791.concat (run796.concat (run801.concat run806))) (by decide +kernel) w786), w806⟩


structure Ready (s : State Word) : Prop where
  heads : MemoryAs s "candidate_vadd_14" 131072 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vadd_19" 16384 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_11" 524288 (fun _ => bf plus16)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (gradients : CandidateGradientJoin.Ready s)
    (coefficients : CandidateHeadGradientWords.Coefficients s) :
    ∃ t, Trace (machine rest) limits (slice targetBody 687 124) s t ∧ Ready t := by
  obtain ⟨a, initial, rotaryInput, headGradient⟩ := heads rest s gradients.key gradients.value coefficients
  obtain ⟨b, keyRot, keyOdd, keyEven⟩ := keyRotary rest a rotaryInput
  have prior := stitch 687 19 35 initial keyRot
  obtain ⟨c, queryRot, queryOdd, queryEven⟩ := queryRotary rest b
    (keep prior (by decide +kernel) gradients.query)
  have beforeSlices := stitch 687 54 35 prior queryRot
  obtain ⟨t, sliced, key, query⟩ := slices rest c
    (keep queryRot (by decide +kernel) keyOdd) (keep queryRot (by decide +kernel) keyEven)
    queryOdd queryEven (keep beforeSlices (by decide +kernel) gradients.query)
  exact ⟨t, stitch 687 89 35 beforeSlices sliced,
    ⟨keep (keyRot.concat (queryRot.concat sliced)) (by decide +kernel) headGradient, key, query⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient
