import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateFirstRowWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateFirstMaskBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage58
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage59
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage60
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage63
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueDot64
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateMaskedValues

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs FirstHeadRows bf fp signed predicate causalOff wideFirstRow firstProbability weight16
   model scoreWord scaledScore witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open BufferBounds (bounds)
open CandidateFirstMaskBinding (names)
open CandidateFirstRowWords (First)


noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private abbrev M (rest : Algebra Word) := model (witnessRest rest)
private abbrev limits := sourceBounds names bounds
private abbrev canonical := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private theorem bind {rest : Algebra Word} {s t : State Word} {a b : List ComputeStmt}
    (ran : Trace (M rest) limits a s t) (same : a = b) : Trace (M rest) limits b s t := same ▸ ran

private theorem keep {rest : Algebra Word} {s t : State Word} {r : RegionName} {code : List ComputeStmt}
    {n : Nat} {word : Nat → Cell Word}
    (ran : Trace (M rest) limits code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word := by
  intro i hi
  exact (preserved (M rest) r i code readonly s t ran.ran).trans (data i hi)

private theorem keep_first {rest : Algebra Word} {s t : State Word} {r : RegionName}
    {code : List ComputeStmt} {word : Cell Word}
    (ran : Trace (M rest) limits code s t) (readonly : code.all (avoids r) = Bool.true)
    (data : First s r word) : First t r word := by
  intro g
  exact (preserved (M rest) r (g.val * 16384) code readonly s t ran.ran).trans (data g)

private theorem adjacent (code : List ComputeStmt) (offset first next : Nat) :
    (code.drop offset).take first ++ (code.drop (offset + first)).take next =
     (code.drop offset).take (first + next) := by
  simpa only [List.drop_drop, Nat.add_comm first offset] using
    (List.take_add (l := code.drop offset) (i := first) (j := next)).symm

attribute [local irreducible] ScoreAddition.evaluate in
private theorem stage56 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 131072) (complete : 131072 ≤ rows)
    (input0 : First s "candidate_vbmm_1" (fp zero32))
    (input1 : MemoryAs s "candidate_vmm_3" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (M rest) limits (ScoreAddition.code rows).surfaceBody s t ∧ First t "candidate_vadd_6" (fp scoreWord) := by
  let a := ScoreAddition.evaluate (witnessRest rest) rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "candidate_vadd_6")
  have ran := ScoreAddition.safe (witnessRest rest) rows s limits (by decide +kernel) (by decide +kernel) fit cap
  exact ⟨a.val, ⟨a.property, ran⟩, CandidateFirstRowWords.add (witnessRest rest) s rows complete input0 input1⟩

attribute [local irreducible] ScoreStage57.evaluate in
private theorem stage57 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 131072) (complete : 131072 ≤ rows)
    (input0 : First s "candidate_vadd_6" (fp scoreWord)) :
    ∃ t, Trace (M rest) limits (ScoreStage57.code rows).surfaceBody s t ∧ First t "candidate_vmul_19" (fp scaledScore) := by
  let a := ScoreStage57.evaluate (witnessRest rest) rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "candidate_vmul_19")
  have ran := ScoreStage57.safe (witnessRest rest) rows s limits (by decide +kernel) fit cap
  exact ⟨a.val, ⟨a.property, ran⟩, CandidateFirstRowWords.scale (witnessRest rest) s rows complete input0⟩

attribute [local irreducible] ScoreStage58.evaluate in
private theorem stage58 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 128) :
    ∃ t, Trace (M rest) limits (ScoreStage58.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vadd_7" rows (fun a => signed ((a : Int) + 128)) := by
  let a := ScoreStage58.evaluate (witnessRest rest) rows s
  have cap := fit.trans (by decide +kernel : 128 ≤ limits "candidate_vadd_7")
  have ran := ScoreStage58.safe (witnessRest rest) rows s limits fit cap
  exact ⟨a.val, ⟨a.property, ran⟩, ScoreStage58.words (witnessRest rest) rows s fit ⟩

attribute [local irreducible] ScoreStage59.evaluate in
private theorem stage59 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 128)
    (input0 : MemoryAs s "candidate_vadd_7" 128 (fun a => signed ((a : Int) + 128))) :
    ∃ t, Trace (M rest) limits (ScoreStage59.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vsub_2" rows (fun a => signed (a : Int)) := by
  let a := ScoreStage59.evaluate (witnessRest rest) rows s
  have cap := fit.trans (by decide +kernel : 128 ≤ limits "candidate_vsub_2")
  have ran := ScoreStage59.safe (witnessRest rest) rows s limits (by decide +kernel) fit cap
  exact ⟨a.val, ⟨a.property, ran⟩, ScoreStage59.words (witnessRest rest) rows s fit input0⟩

attribute [local irreducible] ScoreStage60.evaluate in
private theorem stage60 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 16384)
    (input0 : MemoryAs s "candidate_vsub_2" 128 (fun a => signed (a : Int))) :
    ∃ t, Trace (M rest) limits (ScoreStage60.code rows).surfaceBody s t ∧ MemoryAs t "candidate_vgt" rows (fun a => predicate (causalOff a)) := by
  let a := ScoreStage60.evaluate (witnessRest rest) rows s
  have cap := fit.trans (by decide +kernel : 16384 ≤ limits "candidate_vgt")
  have ran := ScoreStage60.safe (witnessRest rest) rows s limits (by decide +kernel) fit cap
  exact ⟨a.val, ⟨a.property, ran⟩, ScoreStage60.words (witnessRest rest) rows s fit input0⟩

attribute [local irreducible] ScoreStage61.evaluate in
private theorem stage61 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 131072) (complete : 131072 ≤ rows)
    (input0 : MemoryAs s "candidate_vgt" 16384 (fun a => predicate (causalOff a)))
    (input1 : First s "candidate_vmul_19" (fp scaledScore)) :
    ∃ t, Trace (M rest) limits (ScoreStage61.code rows).surfaceBody s t ∧ FirstHeadRows t "candidate_vmasked_fill_2" 8 (fun j => fp (wideFirstRow j)) := by
  let a := ScoreStage61.evaluate (witnessRest rest) rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "candidate_vmasked_fill_2")
  have ran := ScoreStage61.safe (witnessRest rest) rows s limits (by decide +kernel) (by decide +kernel) fit cap
  exact ⟨a.val, ⟨a.property, ran⟩, CandidateFirstRowWords.mask (witnessRest rest) s rows complete input0 input1⟩

attribute [local irreducible] ScoreStage62.evaluate in
private theorem stage62 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 131072) (complete : 131072 ≤ rows)
    (input0 : FirstHeadRows s "candidate_vmasked_fill_2" 8 (fun j => fp (wideFirstRow j))) :
    ∃ t, Trace (M rest) limits (ScoreStage62.code rows).surfaceBody s t ∧ FirstHeadRows t "candidate_vsoftmax" 8 (fun j => fp (firstProbability j)) := by
  let a := ScoreStage62.evaluate (witnessRest rest) rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "candidate_vsoftmax")
  have ran := ScoreStage62.safe (witnessRest rest) rows s limits (by decide +kernel) fit cap
  exact ⟨a.val, ⟨a.property, ran⟩, CandidateFirstRowWords.softmax rest s rows complete input0⟩

attribute [local irreducible] ScoreStage63.evaluate in
private theorem stage63 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 131072) (complete : 131072 ≤ rows)
    (input0 : FirstHeadRows s "candidate_vsoftmax" 8 (fun j => fp (firstProbability j))) :
    ∃ t, Trace (M rest) limits (ScoreStage63.code rows).surfaceBody s t ∧ FirstHeadRows t "candidate_vto_copy_24" 8 (fun j => bf (weight16 j)) := by
  let a := ScoreStage63.evaluate (witnessRest rest) rows s
  have cap := fit.trans (by decide +kernel : 131072 ≤ limits "candidate_vto_copy_24")
  have ran := ScoreStage63.safe (witnessRest rest) rows s limits (by decide +kernel) fit cap
  exact ⟨a.val, ⟨a.property, ran⟩, ScoreStage63.words (witnessRest rest) rows s complete input0⟩

private theorem donor (rest : Algebra Word) (s : State Word)
    (rotary : First s "candidate_vbmm_1" (fp zero32))
    (latent : MemoryAs s "candidate_vmm_3" 131072 (fun _ => fp scoreWord))
    (keys : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (M rest) limits ((canonical.drop 292).take 51) s t ∧ ValueDot64.FirstValueRows t := by
  obtain ⟨s1, a0, w0⟩ := stage56 rest 131072 s (Nat.le_refl _) (Nat.le_refl _) rotary latent
  have r0 := bind a0 ScoreAddition.code_exact
  obtain ⟨s2, a1, w1⟩ := stage57 rest 131072 s1 (Nat.le_refl _) (Nat.le_refl _) w0
  have r1 := bind a1 ScoreStage57.code_exact
  obtain ⟨s3, a2, w2⟩ := stage58 rest 128 s2 (Nat.le_refl _) 
  have r2 := bind a2 ScoreStage58.code_exact
  obtain ⟨s4, a3, w3⟩ := stage59 rest 128 s3 (Nat.le_refl _) w2
  have r3 := bind a3 ScoreStage59.code_exact
  obtain ⟨s5, a4, w4⟩ := stage60 rest 16384 s4 (Nat.le_refl _) w3
  have r4 := bind a4 ScoreStage60.code_exact
  obtain ⟨s6, a5, w5⟩ := stage61 rest 131072 s5 (Nat.le_refl _) (Nat.le_refl _) w4 (keep_first (r2.concat (r3.concat (r4))) (by decide +kernel) w1)
  have r5 := bind a5 ScoreStage61.code_exact
  obtain ⟨s7, a6, w6⟩ := stage62 rest 131072 s6 (Nat.le_refl _) (Nat.le_refl _) w5
  have r6 := bind a6 ScoreStage62.code_exact
  obtain ⟨s8, a7, w7⟩ := stage63 rest 131072 s7 (Nat.le_refl _) (Nat.le_refl _) w6
  have r7 := bind a7 ScoreStage63.code_exact
  have prepared := r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7)))))))
  obtain ⟨t, dot, seen, _⟩ := ValueDot64.execute (witnessRest rest) limits s8 w7
    (keep prepared (by decide +kernel) keys) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have partition :
    ((canonical.drop 292).take 5) ++ (((canonical.drop 297).take 5) ++ (((canonical.drop 302).take 4) ++ (((canonical.drop 306).take 4) ++ (((canonical.drop 310).take 4) ++ (((canonical.drop 314).take 5) ++ (((canonical.drop 319).take 11) ++ (((canonical.drop 330).take 5) ++ (((canonical.drop 335).take 8))))))))) = (canonical.drop 292).take 51 := by
    rw [show ((canonical.drop 330).take 5) ++ ((canonical.drop 335).take 8) =
          (canonical.drop 330).take 13 from adjacent canonical 330 5 8,
      show ((canonical.drop 319).take 11) ++ ((canonical.drop 330).take 13) =
          (canonical.drop 319).take 24 from adjacent canonical 319 11 13,
      show ((canonical.drop 314).take 5) ++ ((canonical.drop 319).take 24) =
          (canonical.drop 314).take 29 from adjacent canonical 314 5 24,
      show ((canonical.drop 310).take 4) ++ ((canonical.drop 314).take 29) =
          (canonical.drop 310).take 33 from adjacent canonical 310 4 29,
      show ((canonical.drop 306).take 4) ++ ((canonical.drop 310).take 33) =
          (canonical.drop 306).take 37 from adjacent canonical 306 4 33,
      show ((canonical.drop 302).take 4) ++ ((canonical.drop 306).take 37) =
          (canonical.drop 302).take 41 from adjacent canonical 302 4 37,
      show ((canonical.drop 297).take 5) ++ ((canonical.drop 302).take 41) =
          (canonical.drop 297).take 46 from adjacent canonical 297 5 41,
      show ((canonical.drop 292).take 5) ++ ((canonical.drop 297).take 46) =
          (canonical.drop 292).take 51 from adjacent canonical 292 5 46]
  exact ⟨t, bind (r0.concat (r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat (r7.concat (dot))))))))) partition, seen⟩

theorem execute (rest : Algebra Word) (s : State Word)
    (rotary : First s "candidate_vbmm_3" (fp zero32))
    (latent : MemoryAs s "candidate_vmm_3" 131072 (fun _ => fp scoreWord))
    (keys : MemoryAs s "candidate_vto_copy_23" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (M rest) bounds ((Kernels.candidate.surfaceBody.drop 337).take 51) s t ∧ ValueDot64.FirstValueRows t := by
  have rotarySource : First (relabel names.symm s) "candidate_vbmm_1" (fp zero32) := by
    intro g
    exact (relabel_mem names.symm s "candidate_vbmm_3" _).trans (rotary g)
  obtain ⟨t, ran, seen⟩ := donor rest (relabel names.symm s) rotarySource
    (source_memory (by decide +kernel) latent) (source_memory (by decide +kernel) keys)
  obtain ⟨executed, safe⟩ := CandidateFirstMaskBinding.bind.transfer (M rest) bounds s t ran.ran ran.safe
  refine ⟨relabel names t, ⟨executed, safe⟩, ?_⟩
  intro g lane
  exact (relabel_mem names t "candidate_vmm_4" _).trans (seen g lane)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateMaskedValues
