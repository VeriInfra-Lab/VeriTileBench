import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.RotaryGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.NormalizationGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Write
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateForward (backend routine keep restore)
open ReuseTailSource (slice limits former donorBody targetBody names)

noncomputable section
set_option maxRecDepth 28500
set_option maxHeartbeats 13000000

private abbrev Solver := local_mla_fa4_hd256_absorb_dx.CandidateBackwardPass.Ready
private abbrev Saved := local_mla_fa4_hd256_absorb_dx.CandidateSaved.Saved

private theorem undo (ren : Renaming) (s : State Word) : relabel ren.symm (relabel ren s) = s := by
  have involution : ren.symm.symm = ren := by cases ren; simp only [Renaming.symm, Equiv.symm_symm]
  have inverse := relabel_inverse ren.symm s
  rwa [involution] at inverse

private theorem retain_inputs {M : Algebra Word} {s t : State Word}
    (ran : Trace M limits (slice targetBody 518 123) s t) (data : CandidateCasts.Inputs s) :
    CandidateCasts.Inputs t :=
  ⟨keep ran (by decide +kernel) data.query, keep ran (by decide +kernel) data.key,
    keep ran (by decide +kernel) data.value, keep ran (by decide +kernel) data.upstream,
    keep ran (by decide +kernel) data.output⟩

private theorem earlier_gradients {M : Algebra Word} {s t : State Word}
    (ran : Trace M limits (slice targetBody 641 123) (relabel (CandidateBackward.names .first) s) t)
    (data : Solver .first s) : Solver .first (relabel names.symm t) :=
  ⟨source_memory (names := names) (source := "candidate_vto_copy_41") (target := "candidate_vto_copy_39") (by decide +kernel)
      (keep ran (by decide +kernel)
        (target_memory (names := CandidateBackward.names .first) (source := "candidate_vto_copy_41")
          (target := "candidate_vto_copy_39") (by decide +kernel) data.query)),
    source_memory (names := names) (source := "candidate_vto_copy_42") (target := "candidate_vto_copy_40") (by decide +kernel)
      (keep ran (by decide +kernel)
        (target_memory (names := CandidateBackward.names .first) (source := "candidate_vto_copy_42")
          (target := "candidate_vto_copy_40") (by decide +kernel) data.key)),
    source_memory (names := names) (source := "candidate_vto_copy_43") (target := "candidate_vto_copy_41") (by decide +kernel)
      (keep ran (by decide +kernel)
        (target_memory (names := CandidateBackward.names .first) (source := "candidate_vto_copy_43")
          (target := "candidate_vto_copy_41") (by decide +kernel) data.value))⟩

private theorem saved_words {M : Algebra Word} {s t : State Word}
    (ran : Trace M limits (slice targetBody 518 246) s t)
    (data : Saved (relabel CandidatePrefixSource.names.symm s)) : Saved (relabel names.symm t) :=
  ⟨source_memory (names := names) (source := "candidate_vto_copy_16") (target := "candidate_vto_copy_18") (by decide +kernel)
      (restore (actual := "candidate_vto_copy_18") ran (by decide +kernel) (by decide +kernel) data.queryInput),
    source_memory (names := names) (source := "candidate_vrsqrt") (target := "candidate_vrsqrt") (by decide +kernel)
      (restore (actual := "candidate_vrsqrt") ran (by decide +kernel) (by decide +kernel) data.queryNorm),
    source_memory (names := names) (source := "candidate_vto_copy_18") (target := "candidate_vto_copy_20") (by decide +kernel)
      (restore (actual := "candidate_vto_copy_20") ran (by decide +kernel) (by decide +kernel) data.keyInput),
    source_memory (names := names) (source := "candidate_vrsqrt_1") (target := "candidate_vrsqrt_1") (by decide +kernel)
      (restore (actual := "candidate_vrsqrt_1") ran (by decide +kernel) (by decide +kernel) data.keyNorm),
    source_memory (names := names) (source := "candidate_vto_copy_1") (target := "candidate_vto_copy_1") (by decide +kernel)
      (restore (actual := "candidate_vto_copy_1") ran (by decide +kernel) (by decide +kernel) data.queryGain),
    source_memory (names := names) (source := "candidate_vto_copy_4") (target := "candidate_vto_copy_4") (by decide +kernel)
      (restore (actual := "candidate_vto_copy_4") ran (by decide +kernel) (by decide +kernel) data.keyGain),
    source_memory (names := names) (source := "candidate_vto_copy") (target := "candidate_vto_copy") (by decide +kernel)
      (restore (actual := "candidate_vto_copy") ran (by decide +kernel) (by decide +kernel) data.queryWeight),
    source_memory (names := names) (source := "candidate_vto_copy_2") (target := "candidate_vto_copy_2") (by decide +kernel)
      (restore (actual := "candidate_vto_copy_2") ran (by decide +kernel) (by decide +kernel) data.queryHeads),
    source_memory (names := names) (source := "candidate_vto_copy_3") (target := "candidate_vto_copy_3") (by decide +kernel)
      (restore (actual := "candidate_vto_copy_3") ran (by decide +kernel) (by decide +kernel) data.keyWeight)⟩

private theorem donor_tail :
    slice donorBody 672 15 ++ (slice donorBody 687 124 ++
      (slice donorBody 811 171 ++ slice donorBody 982 9)) = donorBody.drop 672 := rfl

private theorem target_tail :
    slice targetBody 764 15 ++ (slice targetBody 779 124 ++
      (slice targetBody 903 171 ++ slice targetBody 1074 9)) = targetBody.drop 764 := rfl

private theorem transport_tail (M : Algebra Word) (s t : State Word)
    (proof : Trace M former (donorBody.drop 672) (relabel names.symm s) t) :
    Trace M limits (targetBody.drop 764) s (relabel names t) :=
  ReuseTailSource.transfer M _ _ s t
    (donor_tail ▸ target_tail ▸ ReuseTailSource.join ReuseTailSource.Join.correspondence
      (ReuseTailSource.join ReuseTailSource.RotaryGradient.correspondence
        (ReuseTailSource.join ReuseTailSource.NormalizationGradient.correspondence ReuseTailSource.Write.correspondence)))
    (donor_tail ▸ append (ReuseTailSource.Join.bounded M)
      (append (ReuseTailSource.RotaryGradient.bounded M)
        (append (ReuseTailSource.NormalizationGradient.bounded M) (ReuseTailSource.Write.bounded M)))) proof

private theorem store_layout : slice donorBody 982 9 = donorBody.drop 982 := rfl
private theorem donor_layout : slice donorBody 672 319 = donorBody.drop 672 := rfl

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
private theorem numerical_tail (rest : Algebra Word) (s : State Word)
    (first : Solver .first s) (second : Solver .second s) (saved : Saved s)
    (heads : local_mla_fa4_hd256_absorb_dx.CandidateHeadGradientWords.Coefficients s) :
    ∃ t, Trace (backend rest) former (donorBody.drop 672) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, joined, gradients⟩ := local_mla_fa4_hd256_absorb_dx.CandidateGradientJoin.execute (routine rest) s first second
  obtain ⟨b, rotated, ready⟩ := local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.execute (withLiterals rest) a gradients
    (local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.keep joined (by decide +kernel) heads)
  have agreement := local_mla_fa4_hd256_absorb_dx.BackendAgreement.gradient_model rest
  have rotaryAligned : Trace (backend rest) former (slice donorBody 687 124) a b :=
    Eq.mp (congrArg (fun m => Trace m former (slice donorBody 687 124) a b) agreement) rotated
  have through := local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.stitch 672 15 124 joined rotaryAligned
  have beforeNorm : Saved b :=
    ⟨local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.keep through (by decide +kernel) saved.queryInput,
      local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.keep through (by decide +kernel) saved.queryNorm,
      local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.keep through (by decide +kernel) saved.keyInput,
      local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.keep through (by decide +kernel) saved.keyNorm,
      local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.keep through (by decide +kernel) saved.queryGain,
      local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.keep through (by decide +kernel) saved.keyGain,
      local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.keep through (by decide +kernel) saved.queryWeight,
      local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.keep through (by decide +kernel) saved.queryHeads,
      local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.keep through (by decide +kernel) saved.keyWeight⟩
  obtain ⟨c, normalized, k, q⟩ := local_mla_fa4_hd256_absorb_dx.CandidateGradientTail.execute rest b beforeNorm ready
  obtain ⟨t, written, output⟩ := local_mla_fa4_hd256_absorb_dx.OutputStore.candidate
    (withBf16Negate (withLiterals rest)) c k q
  have store : Trace (backend rest) former (slice donorBody 982 9) c t := pin written store_layout.symm
  have rmsAligned : Trace (backend rest) former (slice donorBody 811 171) b c :=
    Eq.mp (congrArg (fun m => Trace m former (slice donorBody 811 171) b c) agreement) normalized
  have throughNorm := local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.stitch 672 139 171 through rmsAligned
  exact ⟨t, pin (local_mla_fa4_hd256_absorb_dx.CandidateRotaryGradient.stitch 672 310 9 throughNorm store)
    donor_layout, output⟩

private theorem output_port (s : State Word) : (relabel names s).mem "out" 0 = s.mem "out" 0 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend rest
  obtain ⟨a, forward, ready⟩ := CandidateForward.execute rest s input sink gradient
  obtain ⟨oldFirst, firstRun, first⟩ := CandidateBackward.execute (routine rest) .first a ready.casts ready.normalizers
  let b := relabel (CandidateBackward.names .first) oldFirst
  obtain ⟨oldSecond, secondRun, second⟩ := CandidateBackward.execute (routine rest) .second b
    (retain_inputs firstRun ready.casts) (keep firstRun (by decide +kernel) ready.normalizers)
  let c := relabel names oldSecond
  have firstWords := earlier_gradients secondRun first
  have secondWords : Solver .second (relabel names.symm c) := (undo names oldSecond).symm ▸ second
  have layout : slice targetBody 518 123 ++ slice targetBody 641 123 = slice targetBody 518 246 := by
    simpa only [slice, List.drop_drop] using
      (List.take_add (l := targetBody.drop 518) (i := 123) (j := 123)).symm
  have backprop := pin (firstRun.concat secondRun) layout
  have heads : local_mla_fa4_hd256_absorb_dx.CandidateHeadGradientWords.Coefficients (relabel names.symm c) :=
    source_memory (names := names) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_5") (by decide +kernel)
      (keep backprop (by decide +kernel) ready.coefficients)
  obtain ⟨oldResult, numerical, seen⟩ := numerical_tail rest (relabel names.symm c)
    firstWords secondWords (saved_words backprop ready.saved) heads
  have back := concatenate_prefix (body := targetBody) (offset := 518) (count := 246) forward backprop
  exact ⟨relabel names oldResult,
    concatenate_tail (body := targetBody) (offset := 764) back (transport_tail M c oldResult numerical),
    (output_port oldResult).trans seen⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidateExecution
