import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateGradientInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateGradientSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateGradientReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateSinkProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateOutput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateGradientReduction (layout value_gradients_from_casts sink_gradients)

noncomputable section
set_option maxRecDepth 26500
set_option maxHeartbeats 21000000

private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody
private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private abbrev saved (s : State Word) :=
  MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf negativeInf16)

private abbrev joined (s : State Word) :=
  MemoryAs s "candidate_vcat_5" 2048 (fun i => lseCell (i / 8))

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {b : RegionName → Nat} {r : RegionName} {n : Nat} {value : Nat → Cell Word}
    (ran : Trace M b code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n value) : MemoryAs t r n value :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private abbrev products (seq : Sequence) := (layout seq .product).offset
private abbrev sums (seq : Sequence) := (layout seq .weighted).offset

private theorem donor_layout (seq : Sequence) :
    (donor.drop (products seq)).take 11 ++
      ((donor.drop (products seq + 11)).take 15 ++ (donor.drop (sums seq)).take 16) =
      (donor.drop (products seq)).take 42 := by cases seq <;> rfl

attribute [local irreducible] local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate in
private theorem donor_execution (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (first : MemoryAs s (layout seq .upstream).result 262144 (fun _ => fp zero32))
    (second : MemoryAs s (layout seq .values).result 262144 (fun _ => fp zero32))
    (sink : saved s) (lse : MemoryAs s "candidate_vcat_10" 2048 (fun i => lseCell (i / 8))) :
    ∃ t, Trace (backend rest) former ((donor.drop (products seq)).take 42) s t ∧
      MemoryAs t (layout seq .negate).result 8 (fun _ => fp zero32.neg) := by
  obtain ⟨a, dot, rowWords⟩ := value_gradients_from_casts rest seq s first second
  obtain ⟨b, probability, weights⟩ := local_mla_fa4_hd256_absorb_sink_dsink.CandidateSinkProbability.execute rest seq a
    (keep dot (by cases seq <;> decide +kernel) sink)
    (keep dot (by cases seq <;> decide +kernel) lse)
  have middle : Trace (backend rest) former ((donor.drop (products seq + 11)).take 15) a b := by
    cases seq <;> exact probability
  obtain ⟨t, reduced, words⟩ := sink_gradients rest seq b weights
    (keep middle (by cases seq <;> decide +kernel) rowWords)
  exact ⟨t, pin (dot.concat (middle.concat reduced)) (donor_layout seq), words⟩

private theorem first_layout : slice 500 10 ++ slice 510 42 = slice 500 52 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem first (rest : Algebra Word) (s : State Word)
    (upstream : MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16))
    (values : MemoryAs s "candidate_vbmm_3" 524288 (fun _ => bf plus16))
    (sink : saved s) (lse : joined s) :
    ∃ t, Trace (backend rest) limits (slice 500 52) s t ∧
      MemoryAs t "candidate_vneg" 8 (fun _ => fp zero32.neg) := by
  obtain ⟨a, cast, adjoint, output⟩ := CandidateGradientInputs.execute rest .first s upstream values
  let names := CandidateGradientSource.First.names
  let seed := relabel names.symm a
  have lhs : MemoryAs seed "candidate_vto_copy_46" 262144 (fun _ => fp zero32) :=
    source_memory (names := names) (source := "candidate_vto_copy_46") (by decide +kernel) adjoint
  have rhs : MemoryAs seed "candidate_vto_copy_47" 262144 (fun _ => fp zero32) :=
    source_memory (names := names) (source := "candidate_vto_copy_47") (by decide +kernel) output
  have sinks : saved seed :=
    source_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel)
      (keep cast (by decide +kernel) sink)
  have normalizers : MemoryAs seed "candidate_vcat_10" 2048 (fun i => lseCell (i / 8)) :=
    source_memory (names := names) (source := "candidate_vcat_10") (by decide +kernel)
      (keep cast (by decide +kernel) lse)
  obtain ⟨t, ran, words⟩ := donor_execution rest .first seed lhs rhs sinks normalizers
  have finish := CandidateGradientSource.First.transport (backend rest) a t ran
  exact ⟨relabel names t, pin (cast.concat finish) first_layout,
    target_memory (names := names) (target := "candidate_vneg") (by decide +kernel) words⟩

#axiomsClean first

private theorem second_layout : slice 552 10 ++ slice 562 42 = slice 552 52 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem second (rest : Algebra Word) (s : State Word)
    (upstream : MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16))
    (values : MemoryAs s "candidate_vbmm_3" 524288 (fun _ => bf plus16))
    (sink : saved s) (lse : joined s) :
    ∃ t, Trace (backend rest) limits (slice 552 52) s t ∧
      MemoryAs t "candidate_vneg_1" 8 (fun _ => fp zero32.neg) := by
  obtain ⟨a, cast, adjoint, output⟩ := CandidateGradientInputs.execute rest .second s upstream values
  let names := CandidateGradientSource.Second.names
  let seed := relabel names.symm a
  have lhs : MemoryAs seed "candidate_vto_copy_55" 262144 (fun _ => fp zero32) :=
    source_memory (names := names) (source := "candidate_vto_copy_55") (by decide +kernel) adjoint
  have rhs : MemoryAs seed "candidate_vto_copy_56" 262144 (fun _ => fp zero32) :=
    source_memory (names := names) (source := "candidate_vto_copy_56") (by decide +kernel) output
  have sinks : saved seed :=
    source_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel)
      (keep cast (by decide +kernel) sink)
  have normalizers : MemoryAs seed "candidate_vcat_10" 2048 (fun i => lseCell (i / 8)) :=
    source_memory (names := names) (source := "candidate_vcat_10") (by decide +kernel)
      (keep cast (by decide +kernel) lse)
  obtain ⟨t, ran, words⟩ := donor_execution rest .second seed lhs rhs sinks normalizers
  have finish := CandidateGradientSource.Second.transport (backend rest) a t ran
  exact ⟨relabel names t, pin (cast.concat finish) second_layout,
    target_memory (names := names) (target := "candidate_vneg_1") (by decide +kernel) words⟩

#axiomsClean second

private theorem donor_output : donor.drop 560 = (donor.drop 560).take 19 := rfl

private theorem output_layout : slice 604 19 = body.drop 604 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem observed (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s "candidate_vneg" 8 (fun _ => fp zero32.neg))
    (second : MemoryAs s "candidate_vneg_1" 8 (fun _ => fp zero32.neg)) :
    ∃ t, Trace (model rest) limits (body.drop 604) s t ∧ t.mem "out" 0 = bf plus16 := by
  let names := CandidateGradientSource.Output.names
  let seed := relabel names.symm s
  have fst : MemoryAs seed "candidate_vneg" 8 (fun _ => fp zero32.neg) :=
    source_memory (names := names) (source := "candidate_vneg") (by decide +kernel) first
  have snd : MemoryAs seed "candidate_vneg_1" 8 (fun _ => fp zero32.neg) :=
    source_memory (names := names) (source := "candidate_vneg_1") (by decide +kernel) second
  obtain ⟨t, ran, word⟩ := local_mla_fa4_hd256_absorb_sink_dsink.CandidateOutput.execute rest seed (fst 0 (by decide)) (snd 0 (by decide))
  have stored := CandidateGradientSource.Output.transport (model rest) s t (pin ran donor_output)
  have read : MemoryAs t "out" 1 (fun _ => bf plus16) := by
    intro i live
    have zero : i = 0 := by omega
    simpa only [zero] using word
  exact ⟨relabel names t, pin stored output_layout,
    target_memory (names := names) (target := "out") (by decide +kernel) read 0 (by decide)⟩

#axiomsClean observed
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateGradient
