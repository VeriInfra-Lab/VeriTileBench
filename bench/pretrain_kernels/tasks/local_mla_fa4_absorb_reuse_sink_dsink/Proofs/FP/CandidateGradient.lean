import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateGradientInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateGradientReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateGradientOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink
open CandidateLogSumExp (Sequence backend)
open CandidateJoinedOutputs (lseCell)
open CandidateGradientReduction (layout value_gradients_from_casts sink_gradients)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000
attribute [local irreducible] Transfers

private abbrev former := ReferenceTransport.oldBounds
private abbrev limits := ReferenceTransport.bounds
private abbrev donor := SourceLayout.candidate
private abbrev surface := Kernels.candidate.surfaceBody

private abbrev slice (start length : Nat) := (surface.drop start).take length

private def names : Sequence → Renaming
  | .first => CandidateSource.firstGradientTailNames
  | .second => CandidateSource.secondGradientTailNames

private abbrev fromCast (seq : Sequence) := (layout seq .product).offset
private abbrev reduceAt (seq : Sequence) := (layout seq .weighted).offset
private abbrev firstAt (seq : Sequence) := CandidateGradientInputs.start seq

private abbrev sinkValue (s : State Word) :=
  MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf negativeInf16)

private abbrev normalizers (s : State Word) :=
  MemoryAs s "candidate_vcat_5" 2048 (fun i => lseCell (i / 8))

private theorem corr_take {N : Renaming} {a b : List ComputeStmt}
    (same : ProgramCorrespondence N a b) (n : Nat) : ProgramCorrespondence N (a.take n) (b.take n) := by
  induction same generalizing n with
  | empty => cases n <;> exact .empty
  | cons h _ ih => cases n with
    | zero => exact .empty
    | succ n => exact .cons h (ih n)

private theorem corr_drop {N : Renaming} {a b : List ComputeStmt}
    (same : ProgramCorrespondence N a b) (n : Nat) : ProgramCorrespondence N (a.drop n) (b.drop n) := by
  induction same generalizing n with
  | empty => cases n <;> exact .empty
  | cons h next ih => cases n with
    | zero => exact .cons h next
    | succ n => exact ih n

private theorem corr_append {N : Renaming} {a b c d : List ComputeStmt}
    (left : ProgramCorrespondence N a b) (right : ProgramCorrespondence N c d) :
    ProgramCorrespondence N (a ++ c) (b ++ d) := by
  induction left with
  | empty => exact right
  | cons h _ ih => exact .cons h ih

private theorem products_source (seq : Sequence) :
    ProgramCorrespondence (names seq) ((donor.drop (fromCast seq)).take 26) (slice (firstAt seq + 10) 26) := by
  cases seq
  · exact CandidateSource.firstGradientTailPart1
  · exact CandidateSource.secondGradientTailPart1

private theorem reduce_source (seq : Sequence) :
    ProgramCorrespondence (names seq) ((donor.drop (reduceAt seq)).take 16) (slice (firstAt seq + 36) 16) := by
  cases seq
  · exact corr_take CandidateSource.firstGradientTailPart2 16
  · exact corr_take CandidateSource.secondGradientTailPart2 16

private theorem output_source :
    ProgramCorrespondence (names .second) (donor.drop 560) (surface.drop 604) :=
  corr_append (corr_drop CandidateSource.secondGradientTailPart2 16) CandidateSource.secondGradientTailPart3

private def ports : Sequence → List RegionName
  | .first => ["candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vmul_25", "candidate_vsum_1",
      "candidate_vto_copy_18", "candidate_vto_copy_51", "candidate_vsub_9", "candidate_vcat_10", "candidate_vexp_1",
      "candidate_vmul_29", "candidate_vsum_2", "candidate_vneg"]
  | .second => ["candidate_vto_copy_55", "candidate_vto_copy_56", "candidate_vmul_31", "candidate_vsum_3",
      "candidate_vto_copy_18", "candidate_vto_copy_60", "candidate_vsub_13", "candidate_vcat_10", "candidate_vexp_3",
      "candidate_vmul_35", "candidate_vsum_4", "candidate_vneg_1", "candidate_vneg",
      "candidate_vadd_14", "candidate_vadd_15", "candidate_vto_copy_61", "out"]

private theorem capacity (seq : Sequence) (r : RegionName) (used : r ∈ ports seq) :
    former r = sourceBounds (names seq) limits r := by
  have checked : (ports seq).all (fun p => decide (former p = sourceBounds (names seq) limits p)) = Bool.true := by
    cases seq <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem product_bounds (seq : Sequence) (M : Algebra Word) :
    Transfers M former (sourceBounds (names seq) limits) ((donor.drop (fromCast seq)).take 26) := by
  cases seq
  · have same := capacity .first
    prove_bound_transfer same
  · have same := capacity .second
    prove_bound_transfer same

private theorem reduce_bounds (seq : Sequence) (M : Algebra Word) :
    Transfers M former (sourceBounds (names seq) limits) ((donor.drop (reduceAt seq)).take 16) := by
  cases seq
  · have same := capacity .first
    prove_bound_transfer same
  · have same := capacity .second
    prove_bound_transfer same

private theorem output_bounds (M : Algebra Word) :
    Transfers M former (sourceBounds (names .second) limits) (donor.drop 560) := by
  have same := capacity .second
  prove_bound_transfer same

private theorem keep {M : Algebra Word} {b : RegionName → Nat} {body : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word} (ran : Trace M b body s t)
    (frame : body.all (avoids r) = Bool.true) (known : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i live => (preserved M r i body frame s t ran.ran).trans (known i live)

private theorem donor_sources (seq : Sequence) :
    ((donor.drop (fromCast seq)).take 11) ++ ((donor.drop (fromCast seq + 11)).take 15) =
      (donor.drop (fromCast seq)).take 26 := by cases seq <;> rfl

private theorem product_sink_kept (seq : Sequence) :
    ((donor.drop (fromCast seq)).take 11).all (avoids "candidate_vto_copy_18") = Bool.true := by
  cases seq <;> decide +kernel

private theorem product_lse_kept (seq : Sequence) :
    ((donor.drop (fromCast seq)).take 11).all (avoids "candidate_vcat_10") = Bool.true := by
  cases seq <;> decide +kernel

private theorem probability_rows_kept (seq : Sequence) :
    ((donor.drop (fromCast seq + 11)).take 15).all (avoids (layout seq .rows).result) = Bool.true := by
  cases seq <;> decide +kernel

attribute [local irreducible] Kernels.candidate in
private theorem donor_products (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (upstream : MemoryAs s (layout seq .upstream).result 131072 (fun _ => fp zero32))
    (values : MemoryAs s (layout seq .values).result 131072 (fun _ => fp zero32))
    (sink : sinkValue s)
    (lse : MemoryAs s "candidate_vcat_10" 2048 (fun i => lseCell (i / 8))) :
    ∃ t, Trace (backend rest) former ((donor.drop (fromCast seq)).take 26) s t ∧
      MemoryAs t (layout seq .rows).result 1024 (fun _ => fp zero32) ∧
      MemoryAs t (CandidateSinkProbability.probabilityRegion seq) 1024 (fun _ => fp zero32) := by
  obtain ⟨a, dots, dotWords⟩ := value_gradients_from_casts rest seq s upstream values
  obtain ⟨t, ran, weights⟩ := CandidateSinkProbability.execute rest seq a
    (keep dots (product_sink_kept seq) sink) (keep dots (product_lse_kept seq) lse)
  have prob : Trace (backend rest) former ((donor.drop (fromCast seq + 11)).take 15) a t := by
    cases seq <;> exact ran
  have rows : MemoryAs a (layout seq .rows).result 1024 (fun _ => fp zero32) := by cases seq <;> exact dotWords
  exact ⟨t, pin (dots.concat prob) (donor_sources seq), keep prob (probability_rows_kept seq) rows, weights⟩

private abbrev rowRegion (seq : Sequence) := (layout seq .rows).result
private abbrev weightRegion (seq : Sequence) := CandidateSinkProbability.probabilityRegion seq
private abbrev resultRegion (seq : Sequence) := (layout seq .negate).result

attribute [local irreducible] Kernels.candidate relabel in
private theorem products (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (upstream : MemoryAs s (CandidateGradientInputs.target seq .upstream) 131072 (fun _ => fp zero32))
    (values : MemoryAs s (CandidateGradientInputs.target seq .values) 131072 (fun _ => fp zero32))
    (sink : sinkValue s) (lse : normalizers s) :
    ∃ t, Trace (backend rest) limits (slice (firstAt seq + 10) 26) s t ∧
      MemoryAs t (rowRegion seq) 1024 (fun _ => fp zero32) ∧
      MemoryAs t (weightRegion seq) 1024 (fun _ => fp zero32) := by
  let N := names seq
  let seed := relabel N.symm s
  obtain ⟨t, ran, rows, weights⟩ := donor_products rest seq seed
    (source_memory (names := N) (by cases seq <;> decide +kernel) upstream)
    (source_memory (names := N) (by cases seq <;> decide +kernel) values)
    (source_memory (names := N) (by cases seq <;> decide +kernel) sink)
    (source_memory (names := N) (by cases seq <;> decide +kernel) lse)
  have safe := trace (backend rest) former (sourceBounds N limits) _ (product_bounds seq _) seed ran.safe
  exact ⟨relabel N t, (products_source seq).transfer_trace (backend rest) limits s t ran.ran safe,
    target_memory (names := N) (by cases seq <;> decide +kernel) rows,
    target_memory (names := N) (by cases seq <;> decide +kernel) weights⟩

attribute [local irreducible] Kernels.candidate relabel in
private theorem reduction (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (rows : MemoryAs s (rowRegion seq) 1024 (fun _ => fp zero32))
    (weights : MemoryAs s (weightRegion seq) 1024 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) limits (slice (firstAt seq + 36) 16) s t ∧
      MemoryAs t (resultRegion seq) 8 (fun _ => fp zero32.neg) := by
  let N := names seq
  let seed := relabel N.symm s
  have reads : MemoryAs seed (rowRegion seq) 1024 (fun _ => fp zero32) :=
    source_memory (names := N) (by cases seq <;> decide +kernel) rows
  obtain ⟨t, ran, result⟩ := sink_gradients rest seq seed
    (source_memory (names := N) (by cases seq <;> decide +kernel) weights)
    (by cases seq <;> exact reads)
  have safe := trace (backend rest) former (sourceBounds N limits) _ (reduce_bounds seq _) seed ran.safe
  exact ⟨relabel N t, (reduce_source seq).transfer_trace (backend rest) limits s t ran.ran safe,
    target_memory (names := N) (by cases seq <;> decide +kernel) result⟩

private theorem target_sources (seq : Sequence) :
    slice (firstAt seq) 10 ++ (slice (firstAt seq + 10) 26 ++ slice (firstAt seq + 36) 16) =
      slice (firstAt seq) 52 := by cases seq <;> rfl

private theorem inputs_frame (seq : Sequence) :
    (["candidate_vto_copy_18", "candidate_vcat_5"] : List RegionName).all
      (fun r => (slice (firstAt seq) 10).all (avoids r)) = Bool.true := by cases seq <;> decide +kernel

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (upstream : MemoryAs s "candidate_vmm_8" 262144 (fun _ => bf plus16))
    (values : MemoryAs s "candidate_vbmm_3" 262144 (fun _ => bf plus16))
    (sink : sinkValue s) (lse : normalizers s) :
    ∃ t, Trace (backend rest) limits (slice (firstAt seq) 52) s t ∧
      MemoryAs t (resultRegion seq) 8 (fun _ => fp zero32.neg) := by
  obtain ⟨a, cast, left, right⟩ := CandidateGradientInputs.execute rest seq s upstream values
  obtain ⟨b, dot, rows, weights⟩ := products rest seq a left right
    (keep cast (List.all_eq_true.mp (inputs_frame seq) _ (by decide)) sink)
    (keep cast (List.all_eq_true.mp (inputs_frame seq) _ (by decide)) lse)
  obtain ⟨t, sum, output⟩ := reduction rest seq b rows weights
  exact ⟨t, pin (cast.concat (dot.concat sum)) (target_sources seq), output⟩

private theorem output_zero :
    FP.cast .bf16 .ieeeValue (FP.add .ieeeValue (FP.add .ieeeValue zero32.neg zero32) zero32.neg) = plus16 :=
  by decide +kernel

attribute [local irreducible] Kernels.candidate relabel in
theorem observed (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s "candidate_vneg" 8 (fun _ => fp zero32.neg))
    (second : MemoryAs s "candidate_vneg_1" 8 (fun _ => fp zero32.neg)) :
    ∃ t, Trace (model rest) limits (surface.drop 604) s t ∧ t.mem "out" 0 = bf plus16 := by
  let N := names .second
  let seed := relabel N.symm s
  have fst : MemoryAs seed "candidate_vneg" 8 (fun _ => fp zero32.neg) :=
    source_memory (names := N) (by decide +kernel) first
  have snd : MemoryAs seed "candidate_vneg_1" 8 (fun _ => fp zero32.neg) :=
    source_memory (names := N) (by decide +kernel) second
  obtain ⟨t, ran, result⟩ := CandidateGradientOutput.observed rest seed zero32.neg zero32.neg
    (fst 0 (by decide)) (snd 0 (by decide))
  have safe := trace (model rest) former (sourceBounds N limits) _ (output_bounds _) seed ran.safe
  have output : MemoryAs t "out" 1 (fun _ => bf plus16) := by
    intro i hi
    have atZero : i = 0 := by omega
    subst i
    exact result.trans (congrArg bf output_zero)
  exact ⟨relabel N t, output_source.transfer_trace (model rest) limits s t ran.ran safe,
    (target_memory (names := N) (target := "out") (by decide +kernel) output) 0 (by decide)⟩

#axiomsClean products_source
#axiomsClean reduce_source
#axiomsClean output_source
#axiomsClean execute
#axiomsClean observed

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateGradient
